"""Rebuild all article modules in an empty directory and replay the proof objects."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = "RayBase RayOrbit RayLengths RaySplit RayPaper RayRigidity RaySeed RayLocal RayCRT RayRealize RayTest Audit".split()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(test, context):
    if not test:
        raise ValueError(context)


def command(args, cwd=ROOT, env=None):
    proc = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True)
    if proc.returncode:
        print(proc.stdout, file=sys.stderr)
        raise SystemExit(proc.returncode)
    return proc.stdout.strip()


def check_files():
    seen = set()
    for line in (ROOT/"SHA256SUMS").read_text().splitlines():
        digest, name = line.split("  ", 1)
        p = ROOT/name
        require(p.parent == ROOT and not p.is_symlink() and name not in seen, name)
        require(hashlib.sha256(p.read_bytes()).hexdigest() == digest, name)
        seen.add(name)
    required = {m+".lean" for m in MODULES} | {"verify.py", "examples.py", "classify.py", "README.md",
        "lake-manifest.json", "lakefile.toml", "lean-toolchain", "LICENSE-upstream.txt", "NOTICE"}
    require(seen == required, "source inventory")
    require({p.stem for p in ROOT.glob("*.lean")} == set(MODULES), "module inventory")
    require(not list(ROOT.glob("*.olean*")), "remove stray .olean files at the project root")
    print("PASS SHA-256 for all", len(seen), "source and documentation files", flush=True)


def audit_inventory():
    names = []
    for m in MODULES:
        code = (ROOT/(m+".lean")).read_text()
        require(not re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe|extern|run_tac)\b",
                              code), "source check "+m)
        ns = []
        for line in code.splitlines():
            if line.startswith("namespace "):
                ns.append(line.split()[1])
            elif line.startswith("end "):
                require(ns and ns.pop() == line.split()[1], "namespace "+m)
            elif line.startswith("theorem "):
                names.append(".".join(ns+[line.split()[1]]))
        require(not ns, "unclosed namespace "+m)
    checks = (ROOT/"Audit.lean").read_text()
    require(len(names) == len(set(names)) == 214, "theorem inventory")
    require(names == re.findall(r"^#print axioms (\S+)$", checks, re.M), "audit coverage")
    require(len(re.findall(r"^example\b", checks, re.M)) == 32, "contract inventory")
    return set(names)


def dependencies(project, env):
    manifest = json.loads((ROOT/"lake-manifest.json").read_text())
    libs = []
    require(len(manifest["packages"]) == 9, "pins")
    for package in manifest["packages"]:
        name = package["name"]
        p = project/manifest["packagesDir"]/name
        require(p.is_dir(), "missing package "+name+" (see README.md)")
        head = command(["git", "rev-parse", "HEAD"], p, env)
        require(head == package["rev"], "wrong commit "+name+" "+head)
        require(not command(["git", "--no-optional-locks", "status", "--porcelain", "-uno"], p, env),
                "tracked files modified in "+name)
        lib = p/".lake/build/lib/lean"
        if lib.exists():
            libs.append(str(lib.resolve()))
        if name == "mathlib":
            require((lib/"Mathlib.olean").is_file(), "missing Mathlib.olean (see README.md)")
            print("mathlib", head)
    print("PASS 9 pinned revisions and tracked-file checks", flush=True)
    return libs


def audit(log, expected):
    used = set()
    found = set()
    for match in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|"
                             r"does not depend on any axioms)", log):
        theorem, axioms = match.groups()
        require(theorem in expected and theorem not in found, theorem)
        found.add(theorem)
        if axioms:
            used.update(a.strip() for a in axioms.split(","))
    require(expected == found, "missing reports "+str(expected-found))
    require(used <= ALLOWED, "unexpected axiom "+str(used-ALLOWED))
    print("PASS 32 literal checks and", len(found), "named theorem reports")
    print("Axioms used:", ", ".join(sorted(used)), flush=True)


def rebuild(project, expected, verbose):
    env = os.environ.copy()
    for key in ["LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"]:
        env.pop(key, None)
    env["ELAN_TOOLCHAIN"] = (ROOT/"lean-toolchain").read_text().strip()
    env["LEAN_NUM_THREADS"] = "1"
    version = command(["lean", "--version"], env=env)
    require("version 4.33.1," in version, version)
    print(version)
    libs = dependencies(project, env)
    with tempfile.TemporaryDirectory(prefix="ray_lean_") as folder:
        dest = Path(folder)
        require(not list(dest.iterdir()), "build directory must start empty")
        env["LEAN_PATH"] = os.pathsep.join([str(dest)]+libs)
        for mod in MODULES:
            out = dest/(mod+".olean")
            log = command(["lean", "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                           "-DwarningAsError=true", "-o", str(out), mod+".lean"], env=env)
            require(out.is_file() and "sorry" not in log and "warning:" not in log, mod)
            print("PASS fresh Lean build", mod, flush=True)
            if mod == "Audit":
                if verbose:
                    print(log)
                audit(log, expected)
        proof = command(["leanchecker", "-v", *MODULES], env=env)
        seen = re.findall(r"^replaying (\S+)$", proof, re.M)
        require(len(seen) == len(MODULES) and set(seen) == set(MODULES), "kernel replay")
        print(proof)
        print("PASS kernel replay of all twelve local modules", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--deps", type=Path, default=ROOT, help="Lake root with built dependencies")
    parser.add_argument("--verbose", action="store_true", help="print every axiom report")
    args = parser.parse_args()
    check_files()
    inventory = audit_inventory()
    print(command([sys.executable, "-IB", "examples.py"]), flush=True)
    rebuild(args.deps.resolve(), inventory, args.verbose)
