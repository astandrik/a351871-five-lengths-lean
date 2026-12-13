# When Do Five Unit-GCD Run Lengths Occur on a Fixed Ray in the A351871 Recurrence?

Anton Standrik · alphaXiv AI Track preprint · Project release 4 · December 2026

This source package checks the finite-block results in the paper. All
paper-specific proofs, witnesses and checks are included. The external
requirements are Git, Python 3.10+ (standard library), Lean 4.33.1 and nine
pinned Lake dependencies, including Mathlib at commit
0df444a360eaa60ab8c11dca51a86af692955474. There are no compiled objects
or machine-specific paths in the ZIP.

## Verify the project

Clone this repository or extract the attached ZIP. Open a POSIX shell in the
directory containing this README, with elan, Git and Python on PATH.

    MATHLIB_NO_CACHE_ON_UPDATE=1 lake exe cache get Mathlib
    python3 -IB verify.py --verbose

The first command needs network access to obtain dependencies and cached
Mathlib objects. Elan installs the pinned Lean toolchain if needed. Keep
the supplied lake-manifest.json. The second command checks the sources,
runs examples.py, builds the local Lean files in a new empty directory
and calls leanchecker. Its last line on success is

    PASS kernel replay of all twelve local modules

For an offline check with the toolchain already on PATH, point the
verifier at a Lake project with the nine pinned dependency checkouts in
.lake/packages and their built libraries, including Mathlib.olean.

    python3 -IB verify.py --deps /path/to/lake-project --verbose

This is the same local build and audit with another source of dependencies.
Neither mode uses existing local proof objects. The verifier clears
inherited Lean search paths, checks every pinned Git revision and rejects
tracked modifications. It places only the empty build directory and the
external library directories on LEAN_PATH. The compiler and external
library objects are trusted. They are outside the local kernel replay.

The SHA256SUMS file inside the archive covers the other 21 files. It
detects changes after extraction. The verifier checks 32 formal statements,
requires individual axiom reports for all 214 named theorems and allows
only propext, Classical.choice and Quot.sound. Warnings are fatal.
For just the numerical cross-check, run

    python3 -IB examples.py

## What the proof says

Count from label 1, immediately after the initial label g. For fixed
coprime u > v >= 1, the starting pair is (2mu-1,2mv-1) for an arbitrary
positive integer m. All pairs at indices 1 through k+1 increase, labels
1 through k are units and H > 1 divides label k+1. The value k=0 is
allowed. A different scale m may witness each k.

The finite set exactLengths uses a classical membership filter. Its
membership theorem quantifies over all scales without a search cutoff on m.
Five lengths require H = 5, g dividing u-v, and 5 dividing u. In addition,
either g is 7 modulo 30 or g is 17 modulo 30 and 3 divides v.
When gv < u+v these conditions suffice. Each length then has an infinite
arithmetic progression of scales with exact final gcd 5. The boundary
gv = u+v is impossible for eligible triples since the two entries of
(gv, u+v) are coprime and gv >= 7.

For gv > u+v the criterion also requires checking the finitely many positive
scales m satisfying 2m(gv-u-v) < (g-1)(g+2). The two tests can give different
answers. The question concerns finite blocks across different starting pairs.
It does not settle the conjecture about infinite orbits.

## Run the five-length test

    python3 -IB classify.py 15 1 7 5 --construct
    python3 -IB classify.py 5975 166 37 5
    python3 -IB classify.py 19295 536 37 5
    python3 -IB classify.py 285695 7936 37 5
    python3 -IB classify.py 285695 7936 37 5 --exact

Arguments are u, v, g, H. The expected answers are true, true, false,
true, false. The default asks for five distinct lengths with last gcd
a multiple of H. Use --exact to require equality with H. A negative answer
only rules out five. In the bounded branch the script lists one witness
per surviving candidate, pairing its scale and last gcd.

With --construct the unbounded branch also returns pairs [a,b] describing
m = a + b*j for every nonnegative integer j, separately for each length.
For (15,1,7,5) at k=2 the result is [29943,172725]. The paper gives
[18,172725], another valid progression. Trial division of
the determinant factors may be slow for large parameters. The decision
on the unbounded branch needs no factorization. The bounded branch only
visits scales with 2mv = 1 mod g. Its runtime depends on the input.

## Checks added in version 4

- The period of the inverse orbit of (1,1) modulo 5 is exactly 20.
  The proof of distinctness at the first 20 positions uses this exact period.
- At (u,v,g) = (65,2,7) and k = 2, the parameters t = 1+113505j and
  m = 9+794535j for j from 0 to 4 cover all lifts of t = 1 mod 5 to
  modulus 25. They fix the residues at 3, 7, 23 and 47. The five terminal
  gcds are 5, 25, 5, 5, 5 in that order. The Lean files check the shifted
  states and all four actual gcds on each input.
- The strict inequality for unbounded realization is proved in both
  directions. The three bounded examples test the first excluded scale
  m = 702. In each, d_0 = 37 but the new pair has equal entries.
- The printed floor cutoff and initial congruence are equivalent to the
  finite search in Lean. The five-element cardinality test is checked for
  both terminal-label conventions and all H > 1.

## Guide to Lean declarations

| File in namespace RayRuns | Main results |
| --- | --- |
| RayBase.lean | st, up_iff, raise_start, map_actual |
| RayOrbit.lean | source_separates, on_line, lengths_at_prime |
| RayLengths.lean | period_twenty, return_mod_five, distinct_before_twenty, prime_gap, run_class, small_table, power_five, lengths_iff |
| RaySplit.lean | odd_power_bound, return_iff, order_bound, mod_twenty_bound |
| RayPaper.lean | Block, OnRay, membership, five_lengths, twenty |
| RayRigidity.lean | line_rigidity, long_three, rigidity, coprime29, four41 |
| RaySeed.lean | Eligible, Eligible.no_boundary, Eligible.strict_slope, seed_exists, Seed.initial, Seed.shift, Seed.line |
| RayLocal.lean | level_count, Seed.prime_three, Seed.prime_five, Seed.large_prime |
| RayCRT.lean | obstruction_ne, progression, Seed.bad_prime, Seed.prepare |
| RayRealize.lean | ExactRun5, rise_iff, Seed.realize, build_progressions, upward_iff, infinite_iff, infinite_strict_iff |
| RayTest.lean | trial, finite_test, finite_literal, classification, criterion_cardinality, exact_test, lift_residues, full_lifts, lift_witnesses, margin, bounded_exact_four |
| Audit.lean | 32 statement checks and all named theorem axiom reports |

The formal CRT proof imposes congruences modulo prime squares and avoids
other primes at all positions 0 through 18. The optional Python construction
uses only positions through the requested length and reduces the other
prime powers to first powers. The progression need not be unique or minimal.
The Lean proof of the order bound is the chord argument. The comparison with
Schinzel in the paper does not enter the formal proof. The Python program
is an independent implementation of the decision procedure.

The numerical check includes 60 reference witnesses, five controlled lifts,
three searches over 701 scales and the three boundary cases at 702.
It also tests five terms in each of 15 constructed progressions and runs
negative controls and finite residue calculations. It enumerates affine lines for all 94 odd primes below 500.
The universal statements are proved in Lean. No private project or prior
repository is needed for either mode of verification.

## Sources and prior work

- [OEIS A351871](https://oeis.org/A351871), Augusto Santi and Robert
  Gerbicz's comment on arbitrary starting pairs.
- mrkombat, Left to Solve, notes [2275997](https://lefttosolve.com/api/desk/board?problem=oeis-a351871.R1.H1&since=2275996)
  and [2392298](https://lefttosolve.com/api/desk/board?problem=oeis-a351871.R1.H1&since=2392297), on shared primes and finite words.
- ckpxgfnksd-max, Left to Solve, notes [2297736](https://lefttosolve.com/api/desk/board?problem=oeis-a351871.R1.H2&since=2297735)
  and [2298761](https://lefttosolve.com/api/desk/board?problem=oeis-a351871.R1.H2&since=2298760) (10 December 2026).
  These give a density result for realized words and a finite local test
  for positive seeds. Both coordinates can vary. Here the shifted pair
  must stay on the specified ray.
- istamenkovic, [finite_gcd_probe](https://github.com/lefttosolve2/open-math-agents/blob/4de0f196667d15271dfa32a2fed3e2dd1e876837/reductions/oeis-a351871.R1.H2.R1.lean#L303-L338).
  This Lean theorem tests constancy of the gcd along a given affine
  progression. Section 5 constructs suitable progressions separately
  for each target length.
- A. Standrik, [Two Consecutive Runs of Unit GCDs in the A351871 Recurrence](https://www.alphaxiv.org/abs/2612.a351871-gaps-lean).
  The earlier [OnRay](https://github.com/astandrik/a351871-gaps-lean/blob/8538d5278ac9a397865a0d79d97d43becfcd1b02/a351871-gaps/Gaps/WordLifting.lean#L9-L13) chooses the offset.
- A. Schinzel, [Special Lucas sequences, including the Fibonacci sequence, modulo a prime](https://doi.org/10.1017/CBO9780511983917.028),
  Theorem 1, as restated by [Carroll, Jacobson and Somer](https://www.fq.math.ca/Scanned/32-3/carroll.pdf#page=2).
  [Pihko, Theorems 1.1 and 1.2](https://www.fq.math.ca/Scanned/29-4/pihko.pdf#page=1) treats the companion case as well.
- L. Somer and M. Křížek, [Identically distributed second-order linear recurrences modulo p, II](https://www.fq.math.ca/Papers1/54-3/SomerKrizek07172016.pdf),
  especially Theorems 1.1, 1.5, 1.9, 2.7 and 3.11. The scalar frequency
  and period facts are classical. The paper explains how the three-hit
  bound reduces to Schinzel's case when a same-parity collision occurs.
- M. Mantovanelli, [Section 6](https://arxiv.org/abs/2603.19343v3), on
  geometric subsequences at equally spaced indices.
- [Bodin, Dèbes and Najib](https://arxiv.org/abs/2002.02292v2), Theorem 1.1
  and Corollary 1.2, and [Bodin and Dèbes](https://arxiv.org/abs/2105.13883v3),
  Proposition 6.3, on coprime polynomial values and simultaneous families.
  The prime exclusions for this particular fixed ray are proved directly.

The definition st in RayBase.lean adapts Sudharsan Rajendiran's
[open-math-agents statement](https://github.com/lefttosolve2/open-math-agents/blob/cdea317f2ca5713654a86cbce60d195e248b2ef9/statements/oeis-a351871.lean)
(Git blob d1b0958ff9aadbe2baa8ac2bd8c1574081a233f8). Its namespace has been
changed and the rest of the statement file omitted. See LICENSE-upstream.txt
and NOTICE. The proof modules were assembled from the author's A351871
project and extended for this paper. They use a single namespace and
omit unrelated cycle results. The finite CRT step also draws on the author's
previous WordCRT.lean from the first A351871 paper. Codex assisted with the mathematical analysis,
Lean formalization, tests and drafting. OpenResearch supplied the existing
project materials and assisted with literature discovery.
