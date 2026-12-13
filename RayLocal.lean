import RaySeed

/-! # Avoiding the unwanted primes on a prescribed line -/

namespace RayRuns
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 38000

variable {u v g H k m n p i j t x y a b r q : ℕ}

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Cut a parameterized affine line by one nonzero level of the norm. -/
theorem level_count [Fact p.Prime] (np : (5:ZMod p) ≠ 0)
    (d : ZMod p × ZMod p) (nz : d.1 ≠ 0 ∨ d.2 ≠ 0)
    (f : ZMod p → ZMod p × ZMod p) (inj : Function.Injective f)
    (line : ∀ a b, cross5 d (f a)=cross5 d (f b)) (s : ZMod p) (ns : s ≠ 0) :
    (Finset.univ.filter (fun t ↦ form5 (f t)=s)).card ≤ 2 := by
  let I := Finset.univ.filter fun t ↦ form5 (f t)=s
  by_cases ne : I.Nonempty
  · obtain ⟨t,ht⟩ := ne
    have e := (Finset.mem_filter.mp ht).2
    have sub : I.image f ⊆ {f t,mate5 d (f t)} := by
      intro z hz
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
      rw [Finset.mem_insert,Finset.mem_singleton]
      exact at_most_two np nz (e.trans_ne ns)
        ((Finset.mem_filter.mp hb).2.trans e.symm) (line b t)
    change I.card ≤ 2
    rw [← Finset.card_image_of_injective I inj]
    exact (Finset.card_le_card sub).trans Finset.card_le_two
  change I.card ≤ 2
  rw [Finset.not_nonempty_iff_eq_empty.mp ne]
  simp

theorem source_sign [Fact p.Prime] (i : ℕ) :
    form5 (source p i)=1 ∨ form5 (source p i)= -1 := by
  rw [back_form]
  rcases neg_one_pow_eq_or ℤ i with h|h
  · left;rw [h,Int.cast_one]
  right;rw [h,Int.cast_neg,Int.cast_one]

theorem five_targets (hk : k ∈ fiveSet) :
    2*(source 5 k).2-(source 5 k).1=4 ∧
    ∀ i < k, source 5 i ≠ source 5 k := by
  have all : ∀ k : Fin 19, k.val ∈ fiveSet →
      2*(source 5 k.val).2-(source 5 k.val).1=4 := by decide +kernel
  have small : k < 19 := by
    simp only [fiveSet,Finset.mem_insert,Finset.mem_singleton] at hk
    omega
  exact ⟨all ⟨k,small⟩ hk,fun _ hi ↦ distinct_before_twenty hi (by omega)⟩

namespace Seed
variable (s : Seed u v g)

def Safe (p t : ℕ) : Prop :=
  (p ∣ s.q → ¬p ∣ s.quotient t) ∧ ∀ i, s.point p t ≠ source p i

theorem same_point {a b p : ℕ} (eq : a ≡ b [MOD p]) :
    s.point p a=s.point p b := by
  rw [s.shift p a,s.shift p b,(ZMod.natCast_eq_natCast_iff ..).mpr eq]

theorem safe_congr {a b p : ℕ} (eq : a ≡ b [MOD p]) (h : s.Safe p b) : s.Safe p a := by
  refine ⟨?_,fun i ↦ by rw [s.same_point eq];exact h.2 i⟩
  intro d e
  have em : s.quotient a ≡ s.quotient b [MOD p] :=
    (Nat.ModEq.refl s.n).add (eq.mul_left (2*v))
  exact h.1 d ((ZMod.natCast_eq_zero_iff ..).mp
    (((ZMod.natCast_eq_natCast_iff ..).mpr em).symm.trans ((ZMod.natCast_eq_zero_iff ..).mpr e)))

theorem reaches [Fact p.Prime] (pr : p.Prime) (hp : 2 < p)
    (w : ZMod p × ZMod p)
    (line : cross5 (lineDir p u v g) w = (v:ZMod p)*((g:ZMod p)^2+g-2)) :
    ∃ t, s.point p t=w := by
  have nz : (2:ZMod p) ≠ 0 := by
    intro e
    have := Nat.le_of_dvd (by decide : 0 < 2)
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by norm_num;exact e))
    omega
  obtain ⟨a,ha,hb⟩ := along (s.ok.nzd pr) (line.trans (s.line 0).symm)
  refine ⟨(a/2).val,?_⟩
  rw [s.shift,ZMod.natCast_zmod_val, mul_div_cancel₀ _ nz]
  exact Prod.ext ha.symm hb.symm

theorem prime_three : ∃ t, s.Safe 3 t := by
  have z : (v:ZMod 3)*((g:ZMod 3)^2+g-2)=0 := by
    rcases s.ok.classes with h|⟨_,d⟩
    · rw [←ZMod.natCast_mod g 3,show g%3=1 by omega]
      norm_num
    rw [(ZMod.natCast_eq_zero_iff ..).mpr d,zero_mul]
  obtain ⟨t,eq⟩ := s.reaches (by decide : Nat.Prime 3) (by decide) (0,0)
    (by rw [z];simp [cross5])
  refine ⟨t,?_,?_⟩
  · intro _ d
    have h := congrArg Prod.fst eq
    simp only [point,s.right_eq,Nat.cast_mul,(ZMod.natCast_eq_zero_iff ..).mpr d,
      mul_zero,zero_add] at h
    exact one_ne_zero h
  intro i e
  have w := source_sign (p:=3) i
  rw [←e,eq] at w
  exact (by decide +kernel : ¬(form5 ((0,0) : ZMod 3 × ZMod 3)=1 ∨
    form5 ((0,0) : ZMod 3 × ZMod 3)= -1)) w

theorem prime_five (hk : k ∈ fiveSet) :
    ∃ t, s.point 5 t=source 5 k ∧ s.point 25 t ≠ source 25 k := by
  have line : cross5 (lineDir 5 u v g) (source 5 k) =
      (v:ZMod 5)*((g:ZMod 5)^2+g-2) := by
    simp only [cross5,lineDir,Nat.cast_add,Nat.cast_mul,s.ok.g5,
      (ZMod.natCast_eq_zero_iff u 5).mpr s.ok.five]
    linear_combination (v:ZMod 5)*(five_targets hk).1
  obtain ⟨a,e⟩ := s.reaches (by decide : Nat.Prime 5) (by decide) _ line
  by_cases hit : s.point 25 a = source 25 k
  · refine ⟨a+5,(s.same_point (show a+5 ≡ a [MOD 5] by
      unfold Nat.ModEq; omega)).trans e,?_⟩
    intro both
    have h := congrArg Prod.fst (both.trans hit.symm)
    rw [s.shift 25 (a+5),s.shift 25 a] at h
    dsimp only [lineDir] at h
    push_cast at h
    have z : ((↑(5*(2*(g*v)):ℕ)):ZMod 25)=0 := by
      push_cast
      linear_combination h
    have d := (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5)
      (show 5*5 ∣ 5*(2*(g*v)) from (ZMod.natCast_eq_zero_iff ..).mp z))
    have f := (show Nat.Prime 5 by decide).dvd_mul.mp d
    have j := (show Nat.Prime 5 by decide).dvd_mul.mp (f.resolve_left (by decide))
    have h5 := s.ok.classes
    have := j.resolve_right s.ok.v5
    omega
  exact ⟨a,e,hit⟩

theorem large_prime (pr : p.Prime) (hp : 5 < p) : ∃ t, s.Safe p t := by
  let _ : Fact p.Prime := ⟨pr⟩
  have nz (n : ℕ) (l : 0 < n) (r : n < p) : (n:ZMod p) ≠ 0 :=
    fun e ↦ r.not_ge (Nat.le_of_dvd l ((ZMod.natCast_eq_zero_iff ..).mp e))
  have two : (2:ZMod p) ≠ 0 := by simpa using nz 2 (by decide) (by omega)
  have five : (5:ZMod p) ≠ 0 := by simpa using nz 5 (by decide) hp
  let f (z : ZMod p) := s.point p z.val
  have inj : Function.Injective f := by
    intro a b eq
    unfold f at eq
    rw [s.shift p a.val,s.shift p b.val,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at eq
    obtain ⟨e,j⟩ := Prod.mk.inj eq
    rcases s.ok.nzd pr with h|h
    · exact mul_left_cancel₀ two (mul_right_cancel₀ h (add_left_cancel e))
    exact mul_left_cancel₀ two (mul_right_cancel₀ h (add_left_cancel j))
  have line (a b : ZMod p) : cross5 (lineDir p u v g) (f a)=cross5 (lineDir p u v g) (f b) :=
    (s.line _).trans (s.line _).symm
  let S (c : ZMod p) := Finset.univ.filter fun t ↦ form5 (f t)=c
  have card : (S 1 ∪ S (-1)).card ≤ 4 :=
    (Finset.card_union_le ..).trans (Nat.add_le_add (level_count five _ (s.ok.nzd pr) f inj line 1 one_ne_zero)
      (level_count five _ (s.ok.nzd pr) f inj line (-1) (neg_ne_zero.mpr one_ne_zero)))
  let I := Finset.univ.filter fun z : ZMod p ↦ p ∣ s.q ∧ p ∣ s.quotient z.val
  have small : I.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨dv,da⟩ := (Finset.mem_filter.mp ha).2
    have db := (Finset.mem_filter.mp hb).2.2
    have vv : (v:ZMod p) ≠ 0 := by
      intro e
      have j := Nat.dvd_gcd dv ((ZMod.natCast_eq_zero_iff ..).mp e)
      rw [s.qv.gcd_eq_one] at j
      exact pr.ne_one (Nat.eq_one_of_dvd_one j)
    have e := ((ZMod.natCast_eq_zero_iff ..).mpr da).trans
      ((ZMod.natCast_eq_zero_iff ..).mpr db).symm
    simp only [quotient,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val] at e
    exact mul_left_cancel₀ (mul_ne_zero (show (↑(2:ℕ):ZMod p) ≠ 0 by simpa using two) vv)
      (add_left_cancel e)
  have bnd : ((S 1 ∪ S (-1)) ∪ I).card ≤ 5 :=
    (Finset.card_union_le ..).trans (Nat.add_le_add card small)
  have lt : ((S 1 ∪ S (-1)) ∪ I).card < (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ,ZMod.card]
    omega
  obtain ⟨z,_,no⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  refine ⟨z.val,fun d e ↦ no (Finset.mem_union.mpr (.inr
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d,e⟩))),?_⟩
  intro i hit
  apply no
  apply Finset.mem_union.mpr
  left
  apply Finset.mem_union.mpr
  have sig := source_sign (p:=p) i
  rw [← hit] at sig
  exact sig.imp (fun a ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩)
    (fun a ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩)

end Seed
end RayRuns
