import RayLengths

/-! # Split primes and the order of a characteristic root -/

namespace RayRuns
set_option autoImplicit false
set_option maxHeartbeats 6900000
set_option maxRecDepth 38000

variable {x y a b u v p n i t X Y U V q k d g m r s B A Z W M G L K C D h f j α β w H : ℕ}
variable {F : Type} [Field F]

def projection (a : F) (z : F × F) := a*z.1+z.2

theorem norm_split {a : F} (root : a^2+a=1) (z : F × F) :
    projection a z * projection (-1-a) z= -form5 z := by
  unfold projection form5
  linear_combination -(z.1^2)*root

theorem root_distinct {a : F} (root : a^2+a=1) (five : (5:F) ≠ 0) : a ≠ -1-a := by
  intro eq
  apply five
  linear_combination (2*a+1)*eq - 4*root

theorem root_separation {a : F} (root : a^2+a=1) (five : (5:F) ≠ 0)
    {z w : F × F} (same : form5 z=form5 w) (nz : form5 z ≠ 0)
    (e : projection a z=projection a w) : z=w := by
  have v := norm_split root z
  have h : projection a z ≠ 0 := left_ne_zero_of_mul
    (v.trans_ne (neg_ne_zero.mpr nz))
  have b : projection (-1-a) z=projection (-1-a) w := by
    apply mul_left_cancel₀ h
    rw [v,same,e,norm_split root w]
  unfold projection at e b
  have f : (a-(-1-a))*(z.1-w.1)=0 := by linear_combination e-b
  have l := sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_left (sub_ne_zero.mpr (root_distinct root five)))
  rw [l] at e
  exact Prod.ext l (add_left_cancel e)

theorem chord {a : F} (root : a^2+a=1) (five : (5:F) ≠ 0)
    {z w d : F × F} (ne : z ≠ w)
    (same : form5 z=form5 w) (nz : form5 z ≠ 0)
    (line : cross5 d z=cross5 d w) :
    projection (-1-a) d * (projection a z * projection a w)=projection a d * form5 z := by
  have v := norm_split root z
  have t := (norm_split root w).trans (congrArg Neg.neg same.symm)
  have e : projection a z ≠ projection a w :=
    fun h ↦ ne (root_separation root five same nz h)
  have q : projection (-1-a) d*(projection a z-projection a w)=
      projection a d * (projection (-1-a) z-projection (-1-a) w) := by
    unfold projection
    unfold cross5 at line
    linear_combination (-1-2*a)*line
  apply mul_right_cancel₀ (sub_ne_zero.mpr e)
  linear_combination (projection a z*projection a w)*q +
    projection a d*projection a w*v - projection a d*projection a z*t

theorem projection_source [Fact p.Prime] {a : ZMod p} (root : a^2+a=1) (n : ℕ) :
    projection a (source p n)=a^n*(a+1) := by
  induction n with
  | zero => simp [projection,source]
  | succ n ih =>
    have e : source p (n+1)=pull p (source p n) := Function.iterate_succ_apply' ..
    rw [e,pow_succ]
    unfold projection at ih ⊢
    simp only [pull]
    linear_combination a*ih - (source p n).1*root

theorem chord_power [Fact p.Prime] {a : ZMod p} (root : a^2+a=1)
    (five : (5:ZMod p) ≠ 0) (pr : p.Prime) (po : a^(2*r)=1) (od : Odd r)
    {I : Finset ℕ} (h : ∀ i ∈ I, accept p u v g i) (big : 1 < I.card)
    {s : ℤ} (sign : ∀ i ∈ I, signAt i=s) (ss : s*s=1) :
    let d := lineDir p u v g
    projection a d ≠ 0 ∧
    (projection (-1-a) d * (a+1)^2)^r = (projection a d)^r*(s:ZMod p) := by
  obtain ⟨i,hi,j,hj,diff⟩ := Finset.one_lt_card.mp big
  have si := sign i hi
  have sj := sign j hj
  unfold signAt at si sj
  have fi : form5 (source p i)=s := (back_form p i).trans (congrArg (fun z : ℤ ↦ (z:ZMod p)) si)
  have fj : form5 (source p j)=s := (back_form p j).trans (congrArg (fun z : ℤ ↦ (z:ZMod p)) sj)
  have ns : (s:ZMod p) ≠ 0 := by
    rw [←si,Int.cast_pow,Int.cast_neg,Int.cast_one]
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have nd : source p i ≠ source p j := fun e ↦ diff (separated pr h hi hj e)
  have ch := chord root five nd (fi.trans fj.symm) (fi.trans_ne ns)
    ((on_line pr (h _ hi)).2.trans (on_line pr (h _ hj)).2.symm)
  have nz : projection a (lineDir p u v g) ≠ 0 := by
    intro vanish
    rw [vanish,zero_mul] at ch
    have ne (z : ZMod p × ZMod p) (hz : form5 z = s) : projection a z ≠ 0 :=
      left_ne_zero_of_mul ((norm_split root z).trans_ne (neg_ne_zero.mpr (hz.trans_ne ns)))
    have vanish' := (mul_eq_zero.mp ch).resolve_right (mul_ne_zero (ne _ fi) (ne _ fj))
    obtain ⟨nz,_⟩ := on_line pr (h _ hi)
    unfold projection at vanish vanish'
    have h₁ : (a-(-1-a))*(lineDir p u v g).1=0 := by linear_combination vanish-vanish'
    have h₂ := (mul_eq_zero.mp h₁).resolve_left (sub_ne_zero.mpr (root_distinct root five))
    rw [h₂,mul_zero,zero_add] at vanish
    exact nz.elim (fun q ↦ q h₂) (fun q ↦ q vanish)
  have ev : Even (i+j) := (neg_one_pow_eq_one_iff_even (by decide : (-1:ℤ) ≠ 1)).mp
    (by rw [pow_add,si,sj,ss])
  obtain ⟨t,et⟩ := ev
  have ex : (a^(i+j))^r=1 := by
    rw [←pow_mul,show (i+j)*r=2*r*t by rw [et];ring,pow_mul,po,one_pow]
  have se : (s:ZMod p)^r=(s:ZMod p) := by
    rw [←si,Int.cast_pow,Int.cast_neg,Int.cast_one,←pow_mul,mul_comm,pow_mul,od.neg_one_pow]
  rw [fi,projection_source root,projection_source root,
    show a^i*(a+1)*(a^j*(a+1))=(a+1)^2*a^(i+j) by rw [pow_add];ring,←mul_assoc] at ch
  refine ⟨nz,?_⟩
  have e := congrArg (fun z : ZMod p ↦ z^r) ch
  rw [mul_pow _ (a^(i+j)),ex,mul_one,mul_pow _ (s:ZMod p),se] at e
  exact e

theorem odd_power_card [Fact p.Prime] {a : ZMod p} (root : a^2+a=1)
    (np : p ≠ 5) (lt : 2 < p) (po : a^(2*r)=1) (od : Odd r)
    (big : 1 < H) (dvd : p ∣ H) (u v g : ℕ) : (exactLengths u v g H).card ≤ 3 := by
  have pr : p.Prime := Fact.out
  have five : (5:ZMod p) ≠ 0 := by
    intro z
    have d := (ZMod.natCast_eq_zero_iff 5 p).mp (by norm_num;exact z)
    exact np ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 5)).mp d)
  let I := exactLengths u v g H
  have h (i : ℕ) (e : i ∈ I) := accept_smaller ((lengths_iff big).mp e) dvd
  let A := I.filter fun i ↦ signAt i=1
  let B := I.filter fun i ↦ ¬signAt i=1
  have cnt : A.card+B.card=(exactLengths u v g H).card := Finset.card_filter_add_card_filter_not _
  have ha (i : ℕ) (e : i ∈ A) := h i (Finset.mem_filter.mp e).1
  have hb (i : ℕ) (e : i ∈ B) := h i (Finset.mem_filter.mp e).1
  have f (i : ℕ) (e : i ∈ A) : signAt i=1 := (Finset.mem_filter.mp e).2
  have f' (i : ℕ) (e : i ∈ B) : signAt i= -1 :=
    (neg_one_pow_eq_or ℤ i).resolve_left (Finset.mem_filter.mp e).2
  have x := two_signs pr np ha (fun i a j b ↦ (f i a).trans (f j b).symm)
  have y := two_signs pr np hb (fun i a j b ↦ (f' i a).trans (f' j b).symm)
  by_contra! contra
  obtain ⟨nz,e⟩ := chord_power root five pr po od ha (by omega) f (by decide)
  obtain ⟨_,ee⟩ := chord_power root five pr po od hb (by omega) f' (by decide)
  have clash := mul_left_cancel₀ (pow_ne_zero r nz) (e.symm.trans ee)
  rw [Int.cast_one,Int.cast_neg,Int.cast_one] at clash
  have z : (2:ZMod p)=0 := by linear_combination clash
  have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by norm_num;exact z)
  have := Nat.le_of_dvd (by decide : 0 < 2) d
  omega

theorem odd_power_bound [Fact p.Prime] {a : ZMod p} (root : a^2+a=1)
    (np : p ≠ 5) (lt : 2 < p) (po : a^(2*r)=1) (od : Odd r)
    (big : 1 < H) (dvd : p ∣ H) (u v g : ℕ) :
    (exactLengths u v g H).card ≤ 3 ∧ ∀ k ∈ exactLengths u v g H, k < 2*r := by
  refine ⟨odd_power_card root np lt po od big dvd u v g,?_⟩
  intro i hi
  have pr : p.Prime := Fact.out
  have five : (5:ZMod p) ≠ 0 := by
    intro z
    have d := (ZMod.natCast_eq_zero_iff 5 p).mp (by norm_num;exact z)
    exact np ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 5)).mp d)
  have period : source p (2*r) = source p 0 := by
    have e : Even (2*r) := ⟨r,two_mul r⟩
    refine root_separation root five ?_ ?_ ?_
    · rw [back_form,back_form,e.neg_one_pow,pow_zero]
    · rw [back_form,e.neg_one_pow,Int.cast_one]
      exact one_ne_zero
    rw [projection_source root,projection_source root,po,pow_zero]
  have low : 0 < 2*r := Nat.mul_pos (by decide) od.pos
  exact lt_of_not_ge (fun ge ↦ sources_unequal pr (accept_smaller ((lengths_iff big).mp hi) dvd)
    low ge period.symm)

/-- No factor four in the order is equivalent to an odd exponent killing the square. -/
theorem order_iff_odd_power {a : ZMod p} :
    ¬4 ∣ orderOf a ↔ ∃ r : ℕ, Odd r ∧ a^(2*r)=1 := by
  constructor
  · intro h
    by_cases ev : 2 ∣ orderOf a
    · refine ⟨orderOf a / 2, by rw [Nat.odd_iff];omega,?_⟩
      rw [show 2*(orderOf a/2)=orderOf a by omega,pow_orderOf_eq_one]
    refine ⟨orderOf a, by rw [Nat.odd_iff];omega,?_⟩
    rw [mul_comm,pow_mul,pow_orderOf_eq_one,one_pow]
  rintro ⟨r,od,po⟩ bad
  have div : 4 ∣ (2*r) := bad.trans (orderOf_dvd_iff_pow_eq_one.mpr po)
  rw [Nat.odd_iff] at od
  omega

/-- All returns of the pair, independent of the period of any one projection. -/
theorem return_iff [Fact p.Prime] {a : ZMod p} (root : a^2+a=1)
    (np : p ≠ 5) (lt : 2 < p) (n : ℕ) :
    source p n = source p 0 ↔ Nat.lcm 2 (orderOf a) ∣ n := by
  have pr : p.Prime := Fact.out
  have five : (5:ZMod p) ≠ 0 := by
    intro z
    have d := (ZMod.natCast_eq_zero_iff 5 p).mp (by norm_num;exact z)
    exact np ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 5)).mp d)
  have no : (-1 : ZMod p) ≠ 1 := by
    intro he
    have z : (2 : ZMod p)=0 := by linear_combination -he
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by norm_num;exact z)
    have := Nat.le_of_dvd (by decide : 0 < 2) d
    omega
  constructor
  · intro e
    have tiny := congrArg form5 e
    rw [back_form,back_form,pow_zero,Int.cast_one,Int.cast_pow,Int.cast_neg,Int.cast_one] at tiny
    have parity := (neg_one_pow_eq_one_iff_even no).mp tiny
    have t := congrArg (projection a) e
    rw [projection_source root,projection_source root,pow_zero] at t
    have h : a*(a+1)=1 := by rw [mul_add,mul_one,←sq,root]
    have nz : a+1 ≠ 0 := right_ne_zero_of_mul (h.trans_ne one_ne_zero)
    exact Nat.lcm_dvd (even_iff_two_dvd.mp parity)
      (orderOf_dvd_iff_pow_eq_one.mpr (mul_right_cancel₀ nz t))
  intro e
  have ev : Even n := even_iff_two_dvd.mpr ((Nat.dvd_lcm_left _ _).trans e)
  have po : a^n=1 := orderOf_dvd_iff_pow_eq_one.mp ((Nat.dvd_lcm_right _ _).trans e)
  refine root_separation root five ?_ ?_ ?_
  · rw [back_form,back_form,ev.neg_one_pow,pow_zero]
  · rw [back_form,ev.neg_one_pow,Int.cast_one]
    exact one_ne_zero
  rw [projection_source root,projection_source root,po,pow_zero]

/-- Root-order form with the exact return period as the length cutoff. -/
theorem order_bound [Fact p.Prime] {a : ZMod p} (root : a^2+a=1)
    (np : p ≠ 5) (lt : 2 < p) (test : ¬4 ∣ orderOf a)
    (big : 1 < H) (dvd : p ∣ H) (u v g : ℕ) :
    (exactLengths u v g H).card ≤ 3 ∧
      ∀ k ∈ exactLengths u v g H, k < Nat.lcm 2 (orderOf a) := by
  obtain ⟨r,od,po⟩ := order_iff_odd_power.mp test
  refine ⟨(odd_power_bound root np lt po od big dvd u v g).1,?_⟩
  intro i hi
  have nonzero : orderOf a ≠ 0 := fun h ↦ test (by rw [h];exact dvd_zero _)
  have low := Nat.lcm_pos (by decide : 0 < 2) (Nat.pos_of_ne_zero nonzero)
  have per := (return_iff root np lt _).mpr (dvd_refl (Nat.lcm 2 (orderOf a)))
  exact lt_of_not_ge (fun ge ↦ sources_unequal (Fact.out : p.Prime)
    (accept_smaller ((lengths_iff big).mp hi) dvd) low ge per.symm)

theorem root_mod_twenty [Fact p.Prime] (res : p%20=11 ∨ p%20=19) :
    ∃ a : ZMod p, a^2+a=1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have sq : IsSquare (p:ZMod 5) := by
    have e : p%5=1 ∨ p%5=4 := by omega
    rw [←ZMod.natCast_mod p 5]
    rcases e with h|h
    · exact ⟨1,by rw [h];norm_num⟩
    exact ⟨2,by rw [h];decide⟩
  obtain ⟨b,eq⟩ := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
    (by decide : 5%4=1) (by omega : p ≠ 2)).mp sq
  have xpos : (2:ZMod p) ≠ 0 := by
    intro z
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by norm_num;exact z)
    have := Nat.le_of_dvd (by decide : 0 < 2) d
    omega
  have t : b^2=(5:ZMod p) := by rw [pow_two,←eq];norm_num
  refine ⟨(b-1)/2,?_⟩
  field_simp
  linear_combination t

theorem mod_twenty_bound (pr : p.Prime) (res : p%20=11 ∨ p%20=19) (big : 1 < H) (dvd : p ∣ H)
    (u v g : ℕ) :
    (exactLengths u v g H).card ≤ 3 ∧ ∀ k ∈ exactLengths u v g H, k < p-1 := by
  let _ : Fact p.Prime := ⟨pr⟩
  obtain ⟨a,root⟩ := root_mod_twenty res
  have nz : a ≠ 0 := by
    intro z
    rw [z] at root
    simp at root
  have t : 2*((p-1)/2) = p-1 := by omega
  have pow : a^(2*((p-1)/2))=1 := by rw [t,ZMod.pow_card_sub_one_eq_one nz]
  have h := odd_power_bound root (by omega) (by omega) pow (by rw [Nat.odd_iff];omega) big dvd u v g
  rwa [t] at h

theorem concrete_mem (sample : sampleAt H u v g k m) (big : 1 < H) :
    k ∈ exactLengths u v g H :=
  (lengths_iff big).mpr (checked sample)

theorem samples11 :
    sampleAt 11 39 1 19 2 105 ∧
    sampleAt 11 39 1 19 3 181 ∧
    sampleAt 11 39 1 19 5 48 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem lengths11 : exactLengths 39 1 19 11={2,3,5} := by
  have hp : 1 < 11 := by decide
  obtain ⟨h2,h3,h5⟩ := samples11
  have sub : ({2,3,5} : Finset ℕ) ⊆ exactLengths 39 1 19 11 := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact concrete_mem h2 hp
    · exact concrete_mem h3 hp
    · exact concrete_mem h5 hp
  have cnt := (mod_twenty_bound (by decide : Nat.Prime 11) (by decide) hp (dvd_refl 11) 39 1 19).1
  exact (Finset.eq_of_subset_of_card_le sub (cnt.trans (by decide))).symm

theorem samples19 :
    sampleAt 19 51 2 7 4 219 ∧
    sampleAt 19 51 2 7 10 303 ∧
    sampleAt 19 51 2 7 17 5553 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem lengths19 : exactLengths 51 2 7 19={4,10,17} := by
  have hp : 1 < 19 := by decide
  obtain ⟨h4,h10,h17⟩ := samples19
  have sub : ({4,10,17} : Finset ℕ) ⊆ exactLengths 51 2 7 19 := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact concrete_mem h4 hp
    · exact concrete_mem h10 hp
    · exact concrete_mem h17 hp
  have cnt := (mod_twenty_bound (by decide : Nat.Prime 19) (by decide) hp (dvd_refl 19) 51 2 7).1
  exact (Finset.eq_of_subset_of_card_le sub (cnt.trans (by decide))).symm

end RayRuns
