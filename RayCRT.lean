import RayLocal

/-! # A finite set of exceptional primes and one progression for each target -/

namespace RayRuns
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 38000

variable {u v g H k m n p i j t x y a b r q : ℕ}

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def backZ : ℕ → ℤ × ℤ
  | 0 => (1,1)
  | j+1 => ((backZ j).2-(backZ j).1,(backZ j).1)

theorem reduce_back (p i : ℕ) :
    source p i=(((backZ i).1:ZMod p),((backZ i).2:ZMod p)) := by
  induction i with
  | zero => simp [source,backZ]
  | succ i ih =>
    have e : source p (i+1)=pull p (source p i) := Function.iterate_succ_apply' ..
    rw [e,ih]
    simp only [pull,backZ,Int.cast_sub]

/-- Every prime where the forced pair at position i can have a common
    factor divides this fixed determinant. -/
def obstruction (u v g i : ℕ) : ℤ :=
  (g:ℤ)*v*(backZ i).2-((u:ℤ)+v)*(backZ i).1-(v:ℤ)*(g^2+(g:ℤ)-2)

theorem obstruction_mod [Fact p.Prime] (u v g i : ℕ) :
    (↑(obstruction u v g i):ZMod p)=
      cross5 (lineDir p u v g) (source p i)-(v:ZMod p)*((g:ZMod p)^2+g-2) := by
  rw [reduce_back]
  unfold obstruction cross5 lineDir
  dsimp only
  push_cast
  ring

theorem obstruction_ne (h : Eligible u v g) (i : ℕ) (lt : i ≤ 18) :
    obstruction u v g i ≠ 0 := by
  intro e
  have eq := obstruction_mod (p:=5) u v g i
  rw [e,Int.cast_zero] at eq
  simp only [cross5,lineDir,Nat.cast_add,Nat.cast_mul,h.g5,
    (ZMod.natCast_eq_zero_iff u 5).mpr h.five] at eq
  have ev : (v:ZMod 5) ≠ 0 := mt (ZMod.natCast_eq_zero_iff v 5).mp h.v5
  have at5 : 2*(source 5 i).2-(source 5 i).1=4 := by
    apply mul_left_cancel₀ ev
    linear_combination -eq
  have table : ∀ j : Fin 19, 2*(source 5 j.val).2-(source 5 j.val).1=4 →
      0 < (backZ j.val).1 ∧ (backZ j.val).2 ≤ 0 := by decide +kernel
  obtain ⟨pos,neg⟩ := table ⟨i,by omega⟩ at5
  change 0 < (backZ i).1 at pos
  change (backZ i).2 ≤ 0 at neg
  have a : (g:ℤ)*v*(backZ i).2 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) neg
  have vp : (0:ℤ) < v := by exact_mod_cast h.pos
  have gp : (7:ℤ) ≤ g := by exact_mod_cast h.big
  have b : 0 < ((u:ℤ)+v)*(backZ i).1 := by positivity
  have c : 0 < (v:ℤ)*((g:ℤ)^2+g-2) := mul_pos vp (by nlinarith)
  unfold obstruction at e
  linarith only [a,b,c,e]

/-- CRT over squares of distinct primes. Keeping the same exponent also
    at 5 makes the lift excluding a factor of 25 persistent. -/
theorem progression (S : Finset ℕ) (pr : ∀ p ∈ S, Nat.Prime p) (f : ℕ → ℕ) :
    ∃ a b : ℕ, 0 < b ∧ ∀ t p : ℕ, p ∈ S → a+b*t ≡ f p [MOD p^2] := by
  have pos (p : ℕ) (mem : p ∈ S) : p^2 ≠ 0 := pow_ne_zero _ (pr p mem).ne_zero
  have cp : (S : Set ℕ).Pairwise (Function.onFun Nat.Coprime (fun p ↦ p^2)) := by
    intro p hp q hq neq
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (pr p hp) (pr q hq)).mpr neq)
  obtain ⟨a,ok⟩ := Nat.chineseRemainderOfFinset f (fun p ↦ p^2) S pos cp
  let b := ∏ p ∈ S, p^2
  refine ⟨a,b,Finset.prod_pos (fun p hp ↦ pow_pos (pr p hp).pos _),?_⟩
  intro t p hp
  have d : p^2 ∣ b := Finset.dvd_prod_of_mem (fun p ↦ p^2) hp
  obtain ⟨z,e⟩ := d
  have same : a+b*t ≡ a [MOD p^2] := by
    rw [e,Nat.mul_assoc]
    exact Nat.add_mul_mod_self_left _ _ _
  exact same.trans (ok p hp)

namespace Seed
variable (s : Seed u v g)

def product : ℕ := s.q * ∏ i ∈ Finset.range 19, (obstruction u v g i).natAbs

theorem product_pos : 0 < s.product := by
  apply Nat.mul_pos s.qpos
  apply Finset.prod_pos
  intro i hi
  exact Int.natAbs_pos.mpr (obstruction_ne s.ok i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

theorem bad_prime (pr : p.Prime) (hit : s.point p t=source p i) (hi : i ≤ 18) :
    p ∣ s.product := by
  let _ : Fact p.Prime := ⟨pr⟩
  have e := obstruction_mod (p:=p) u v g i
  rw [←hit,s.line,sub_self] at e
  have d : p ∣ (obstruction u v g i).natAbs :=
    Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e)
  exact d.trans (dvd_mul_of_dvd_right
    (Finset.dvd_prod_of_mem (fun n ↦ (obstruction u v g n).natAbs)
      (Finset.mem_range.mpr (show i < 19 by omega))) _)

structure Ready (s : Seed u v g) (k t : ℕ) : Prop where
  target : s.point 5 t=source 5 k
  lift : s.point 25 t ≠ source 25 k
  starts : ∀ p : ℕ, p.Prime → 2 < p → p ∣ s.q → ¬p ∣ s.quotient t
  clean : ∀ p : ℕ, p.Prime → 2 < p → p ≠ 5 → ∀ i ≤ k, s.point p t ≠ source p i

theorem prepare (hk : k ∈ fiveSet) :
    ∃ a b : ℕ, 0 < b ∧ ∀ j, s.Ready k (a+b*j) := by
  have small : k ≤ 18 := by
    simp only [fiveSet,Finset.mem_insert,Finset.mem_singleton] at hk
    omega
  let S := insert 5 s.product.primeFactors
  have pr (p : ℕ) (hp : p ∈ S) : p.Prime := by
    rcases Finset.mem_insert.mp hp with rfl|e
    · decide
    exact (Nat.mem_primeFactors.mp e).1
  have localData (p : ℕ) :
      ∃ t, (p=5 → s.point 5 t=source 5 k ∧ s.point 25 t ≠ source 25 k) ∧
        (p.Prime → 2 < p → p ≠ 5 → s.Safe p t) := by
    by_cases h : p=5
    · obtain ⟨t,e⟩ := s.prime_five hk
      exact ⟨t,fun _ ↦ e,fun _ _ d ↦ (d h).elim⟩
    by_cases c : p.Prime ∧ 2 < p
    · have a : ∃ t, s.Safe p t := by
        by_cases f : 5 < p
        · exact s.large_prime c.1 f
        have np : p ≠ 4 := fun e ↦ (by decide : ¬Nat.Prime 4) (e ▸ c.1)
        have z : p=3 := by omega
        rw [z]
        exact s.prime_three
      obtain ⟨t,e⟩ := a
      exact ⟨t,fun z ↦ (h z).elim,fun _ _ _ ↦ e⟩
    exact ⟨0,fun z ↦ (h z).elim,fun w l _ ↦ (c ⟨w,l⟩).elim⟩
  choose f hf using localData
  obtain ⟨a,b,pb,plan⟩ := progression S pr f
  refine ⟨a,b,pb,?_⟩
  intro j
  have c : a+b*j ≡ f 5 [MOD 25] := plan j 5 (Finset.mem_insert_self ..)
  have aux (p : ℕ) (e : p.Prime) (l : 2 < p) (ne : p ≠ 5) (d : p ∣ s.product) :
      s.Safe p (a+b*j) := by
    have mem : p ∈ S := Finset.mem_insert_of_mem
      (Nat.mem_primeFactors.mpr ⟨e,d,s.product_pos.ne'⟩)
    exact s.safe_congr ((plan j p mem).of_dvd (by exact dvd_pow_self p (by decide : 2 ≠ 0)))
      ((hf p).2 e l ne)
  refine ⟨(s.same_point (c.of_dvd (by decide : 5 ∣ 25))).trans ((hf 5).1 rfl).1,
    by rw [s.same_point c];exact ((hf 5).1 rfl).2,?_,?_⟩
  · intro p e l d
    have ne : p ≠ 5 := by rintro rfl;exact s.q5 d
    exact (aux p e l ne (dvd_mul_of_dvd_left d _)).1 d
  intro p e l ne i hi hit
  exact (aux p e l ne (s.bad_prime e hit (hi.trans small))).2 i hit

end Seed
end RayRuns
