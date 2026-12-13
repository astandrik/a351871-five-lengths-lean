import RayRigidity

/-! # Primitive directions, the first gcd, and a one-parameter family -/

namespace RayRuns
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 38000

variable {u v g H k m n p i j t x y a b r q : ℕ}

def fiveSet : Finset ℕ := {2,6,10,14,18}

/-- The conditions common to both slope regimes. -/
structure Eligible (u v g : ℕ) : Prop where
  pos : 0 < v
  lt : v < u
  prim : u.Coprime v
  div : g ∣ u-v
  five : 5 ∣ u
  classes : g%30=7 ∨ (g%30=17 ∧ 3 ∣ v)

theorem Eligible.odd (h : Eligible u v g) : Odd g := by
  have := h.classes
  rw [Nat.odd_iff]
  omega

theorem Eligible.big (h : Eligible u v g) : 7 ≤ g := by
  have := h.classes
  omega

theorem Eligible.coprime (h : Eligible u v g) : (u-v).Coprime v :=
  (Nat.coprime_sub_self_left h.lt.le).mpr h.prim

theorem Eligible.gv (h : Eligible u v g) : g.Coprime v :=
  Nat.Coprime.of_dvd_left h.div h.coprime

theorem Eligible.v5 (h : Eligible u v g) : ¬5 ∣ v := by
  intro d
  have f := Nat.dvd_gcd h.five d
  rw [h.prim.gcd_eq_one] at f
  omega

theorem Eligible.g5 (h : Eligible u v g) : (g : ZMod 5) = 2 := by
  have := h.classes
  rw [← ZMod.natCast_mod g 5, show g%5=2 by omega]
  norm_num

theorem Eligible.nzd (h : Eligible u v g) (pr : p.Prime) :
    (lineDir p u v g).1 ≠ 0 ∨ (lineDir p u v g).2 ≠ 0 := by
  by_contra! no
  have d := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff (g*v) p).mp no.1)
    ((ZMod.natCast_eq_zero_iff (u+v) p).mp no.2)
  rw [(cop_initial h.prim h.div h.lt.le h.odd).gcd_eq_one] at d
  exact pr.ne_one (Nat.eq_one_of_dvd_one d)

/-- A primitive line direction with equal entries would have both entries 1. -/
theorem Eligible.no_boundary (h : Eligible u v g) : g*v ≠ u+v := by
  intro e
  have hc := cop_initial h.prim h.div h.lt.le h.odd
  rw [←e,Nat.coprime_iff_gcd_eq_one,Nat.gcd_self] at hc
  have := Nat.le_mul_of_pos_right g h.pos
  have := h.big
  omega

theorem Eligible.strict_slope (h : Eligible u v g) :
    g*v ≤ u+v ↔ g*v < u+v :=
  ⟨fun le ↦ lt_of_le_of_ne le h.no_boundary,fun lt ↦ lt.le⟩

theorem Eligible.fee_pos (h : Eligible u v g) : 0 < fee g := by
  have := h.big
  have e := fee_double (show 0 < g by omega)
  omega

/-- Choose one solution of 2mv = 1 mod g, before imposing the exact gcd. -/
structure Seed (u v g : ℕ) where
  ok : Eligible u v g
  q : ℕ
  diff : u = v+g*q
  m : ℕ
  n : ℕ
  start : 2*m*v = g*n+1

theorem seed_exists (h : Eligible u v g) : Nonempty (Seed u v g) := by
  obtain ⟨q,hq⟩ := h.div
  have hl := h.lt
  have hb := h.big
  let _ : NeZero g := ⟨by omega⟩
  have cop : (2*v).Coprime g :=
    (Nat.coprime_two_left.mpr h.odd).mul_left h.gv.symm
  let z := ((↑(2*v) : ZMod g)⁻¹).val
  have ut := (ZMod.isUnit_iff_coprime (2*v) g).mpr cop
  have e : (↑(2*z*v) : ZMod g) = ↑(1:ℕ) := by
    rw [show 2*z*v=z*(2*v) by ring,Nat.cast_mul]
    unfold z
    rw [ZMod.natCast_zmod_val,ZMod.inv_mul_of_unit _ ut,Nat.cast_one]
  have md := (ZMod.natCast_eq_natCast_iff ..).mp e
  have low : 1 ≤ 2*z*v := by
    by_contra! hw
    rw [show 2*z*v=0 by omega] at md
    unfold Nat.ModEq at md
    rw [Nat.zero_mod,Nat.mod_eq_of_lt (by omega : 1 < g)] at md
    omega
  obtain ⟨n,hn⟩ := (Nat.modEq_iff_dvd' low).mp md.symm
  exact ⟨⟨h,q,by omega,z,n,by omega⟩⟩

namespace Seed
variable (s : Seed u v g)

def scale (t : ℕ) := s.m+g*t
def quotient (t : ℕ) := s.n+2*v*t
def leftTerm (t : ℕ) := 2*(s.scale t*u)-1
def rightTerm (t : ℕ) := 2*(s.scale t*v)-1
def after (t : ℕ) := g+2*s.quotient t+2*s.scale t*s.q

theorem relation (t : ℕ) : 2*s.scale t*v=g*s.quotient t+1 := by
  unfold scale quotient
  linear_combination s.start

theorem positive (t : ℕ) : 0 < s.scale t := by
  have := s.relation t
  by_contra! le
  rw [show s.scale t = 0 by omega] at this
  simp at this

theorem qpos : 0 < s.q := by
  have := s.diff
  have := s.ok.lt
  by_contra! l
  have w := s.diff
  rw [show s.q = 0 by omega,mul_zero] at w
  omega

theorem qv : s.q.Coprime v :=
  Nat.Coprime.of_dvd_left (show s.q ∣ u-v from
    (show u-v=g*s.q by have := s.diff; omega) ▸ dvd_mul_left s.q g) s.ok.coprime

theorem q5 : ¬5 ∣ s.q := by
  intro d
  have e := s.ok.five
  rw [s.diff] at e
  exact s.ok.v5 ((Nat.dvd_add_left (dvd_mul_of_dvd_right d g)).mp e)

theorem right_eq (t : ℕ) : s.rightTerm t=g*s.quotient t := by
  rw [rightTerm,←mul_assoc,s.relation]
  omega

theorem left_eq (t : ℕ) : s.leftTerm t=g*(2*s.scale t*s.q+s.quotient t) := by
  unfold leftTerm
  have e : 2*(s.scale t*u)=g*(2*s.scale t*s.q+s.quotient t)+1 := by
    conv_lhs => arg 2; arg 2; rw [s.diff]
    linear_combination s.relation t
  omega

theorem initial {t : ℕ} (co : (s.quotient t).Coprime s.q) :
    Nat.gcd (s.leftTerm t) (s.rightTerm t)=g := by
  have a : (2*s.scale t).Coprime (s.quotient t) := by
    apply Nat.coprime_of_dvd
    intro p pr d w
    have e := dvd_mul_of_dvd_left d v
    rw [s.relation] at e
    exact pr.ne_one (Nat.eq_one_of_dvd_one
      ((Nat.dvd_add_right (dvd_mul_of_dvd_right w g)).mp e))
  rw [s.left_eq,s.right_eq,Nat.gcd_mul_left,
    Nat.coprime_iff_gcd_eq_one.mp (Nat.coprime_add_self_left.mpr (a.mul_left co.symm)),mul_one]

theorem output_eq {t : ℕ} (eq : Nat.gcd (s.leftTerm t) (s.rightTerm t)=g) :
    output (s.leftTerm t) (s.rightTerm t) = s.after t := by
  have h := s.ok.big
  rw [output,eq,s.left_eq,s.right_eq,←mul_add,Nat.mul_div_cancel_left _ (by omega : 0 < g)]
  unfold after
  ring

/-- The state after the first step, shifted by one. -/
def point (p t : ℕ) : ZMod p × ZMod p :=
  ((s.rightTerm t:ZMod p)+1,(s.after t:ZMod p)+1)

theorem actual {t : ℕ} (eq : Nat.gcd (s.leftTerm t) (s.rightTerm t)=g) (p : ℕ) :
    atUnit p (s.leftTerm t) (s.rightTerm t) 0=s.point p t := by
  change (_, (↑(output (s.leftTerm t) (s.rightTerm t)) : ZMod p)+1)=_
  rw [s.output_eq eq]
  rfl

theorem line [Fact p.Prime] (t : ℕ) :
    cross5 (lineDir p u v g) (s.point p t) =
       (v:ZMod p)*((g:ZMod p)^2+g-2) := by
  have f := congrArg (fun z : ℕ ↦ (z : ZMod p)) s.diff
  have r := congrArg (fun z : ℕ ↦ (z : ZMod p)) (s.relation t)
  unfold point
  rw [s.right_eq]
  simp only [cross5,lineDir,after]
  push_cast at f r ⊢
  rw [f]
  linear_combination (g:ZMod p)*s.q*r

theorem shift (p t : ℕ) :
    s.point p t = ((s.point p 0).1+2*(t:ZMod p)*(lineDir p u v g).1,
      (s.point p 0).2+2*(t:ZMod p)*(lineDir p u v g).2) := by
  have f := congrArg (fun z : ℕ ↦ (z : ZMod p)) s.diff
  simp only [point,s.right_eq,after,quotient,scale,lineDir]
  push_cast at f ⊢
  rw [f]
  apply Prod.ext <;> dsimp only <;> ring

end Seed
end RayRuns
