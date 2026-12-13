import RayOrbit

/-! # Counting lengths and scale classes for a terminal divisor -/

namespace RayRuns
set_option autoImplicit false
set_option maxHeartbeats 6900000
set_option maxRecDepth 38000

variable {x y a b u v p n i t X Y U V q k d g m r s B A Z W M G L K C D h f j α β w H : ℕ}

def sampleAt (p u v g k m : ℕ) :=
  let x := 2*(m*u)-1
  let y := 2*(m*v)-1
  x%2=1 ∧ y%2=1 ∧ y < x ∧ width x y=u ∧ depth x y=v ∧ firstDiv x y=g ∧
    (∀ i : Fin (k+1), ¬descent x y (i.val+1)) ∧
    Nat.gcd (st x y (k+1)).1 (st x y (k+1)).2=p

instance sampleDec (p u v g k m : ℕ) : Decidable (sampleAt p u v g k m) := by
  unfold sampleAt
  dsimp only
  infer_instance

theorem checked (h : sampleAt p u v g k m) : accept p u v g k := by
  obtain ⟨ox,oy,l,r,s,t,gap,z⟩ := h
  exact ⟨_,_,Nat.odd_iff.mpr ox,Nat.odd_iff.mpr oy,l,r,s,t,
    fun i hi ↦ gap ⟨i,by omega⟩,dvd_of_eq z.symm⟩

theorem samples3 :
    sampleAt 3 4 1 3 0 2 ∧
    sampleAt 3 4 1 3 2 17 ∧
    sampleAt 3 4 1 3 7 5 := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem sharp3 :
    ∃ I : Finset ℕ, I.card=3 ∧ ∀ i ∈ I, accept 3 4 1 3 i := by
  obtain ⟨h0,h2,h7⟩ := samples3
  refine ⟨{0,2,7},by decide +kernel,?_⟩
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact checked h0
  · exact checked h2
  · exact checked h7

theorem samples7 :
    sampleAt 7 8 1 7 0 60 ∧
    sampleAt 7 8 1 7 2 144 ∧
    sampleAt 7 8 1 7 11 81 ∧
    sampleAt 7 8 1 7 15 1446 := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem sharp7 :
    ∃ I : Finset ℕ, I.card=4 ∧ ∀ i ∈ I, accept 7 8 1 7 i := by
  obtain ⟨h0,h2,h11,h15⟩ := samples7
  refine ⟨{0,2,11,15},by decide +kernel,?_⟩
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact checked h0
  · exact checked h2
  · exact checked h11
  · exact checked h15

theorem samples5 :
    sampleAt 5 15 1 7 2 18 ∧
    sampleAt 5 15 1 7 6 60 ∧
    sampleAt 5 15 1 7 10 102 ∧
    sampleAt 5 15 1 7 14 354 ∧
    sampleAt 5 15 1 7 18 186 := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem sharp5 :
    ∃ I : Finset ℕ, I.card=5 ∧ ∀ i ∈ I, accept 5 15 1 7 i := by
  obtain ⟨h2,h6,h10,h14,h18⟩ := samples5
  refine ⟨{2,6,10,14,18},by decide +kernel,?_⟩
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact checked h2
  · exact checked h6
  · exact checked h10
  · exact checked h14
  · exact checked h18

def fan (p : ℕ) [Fact p.Prime] : Finset (ZMod p × ZMod p) :=
  insert (mate5 (0,1) (1,1)) (Finset.univ.image fun s ↦ mate5 (1,s) (1,1))

theorem fan_count [Fact p.Prime] : (fan p).card ≤ p+1 := by
  apply (Finset.card_insert_le ..).trans
  apply Nat.add_le_add_right
  apply Finset.card_image_le.trans
  rw [Finset.card_univ,ZMod.card]

theorem in_fan [Fact p.Prime] {z : ZMod p × ZMod p}
    (five : (5:ZMod p) ≠ 0) (f : form5 z=1) : z ∈ fan p := by
  have one : form5 ((1,1):ZMod p × ZMod p)=1 := by simp [form5]
  have pos : form5 ((1,1):ZMod p × ZMod p) ≠ 0 := by rw [one];exact one_ne_zero
  by_cases base : z=(1,1)
  · subst z
    apply Finset.mem_insert.mpr
    right
    refine Finset.mem_image.mpr ⟨3,Finset.mem_univ _,?_⟩
    have q : polar5 ((1,3):ZMod p × ZMod p) (1,1)=0 := by
      unfold polar5
      dsimp
      ring
    simp [mate5,q]
  by_cases x : z.1=1
  · have h : cross5 ((0,1):ZMod p × ZMod p) z=cross5 (0,1) (1,1) := by simp [cross5,x]
    exact Finset.mem_insert.mpr (.inl
      ((at_most_two five (.inr one_ne_zero) pos (f.trans one.symm) h).resolve_left base))
  let s := (z.2-1)/(z.1-1)
  have h : cross5 ((1,s):ZMod p × ZMod p) z=cross5 (1,s) (1,1) := by
    have ne := sub_ne_zero.mpr x
    simp only [cross5,s]
    field_simp
    ring
  exact Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr ⟨s,Finset.mem_univ _,
    ((at_most_two five (.inl one_ne_zero) pos (f.trans one.symm) h).resolve_left base).symm⟩))

theorem source_cover [Fact p.Prime] (five : (5:ZMod p) ≠ 0) (i : ℕ) :
    source p i ∈ fan p ∪ (fan p).image (pull p) := by
  have h := back_form p i
  apply Finset.mem_union.mpr
  rcases neg_one_pow_eq_or ℤ i with w|w
  · rw [w,Int.cast_one] at h
    exact .inl (in_fan five h)
  right
  rw [w,Int.cast_neg,Int.cast_one] at h
  let z := source p i
  have e : form5 (z.2,z.1+z.2)=1 := by
    change form5 z= -1 at h
    unfold form5 at h ⊢
    dsimp only
    linear_combination -h
  exact Finset.mem_image.mpr ⟨_,in_fan five e,Prod.ext (by simp [pull,z]) rfl⟩

theorem sources_unequal (pr : p.Prime) (h : accept p u v g k) (lt : i < n) (le : n ≤ k) :
    source p i ≠ source p n := by
  intro eq
  have e := congrArg ((pull p)^[k-n]) eq
  unfold source at e
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply,Nat.sub_add_cancel le] at e
  exact source_separates (i:=k-n+i) pr h (by omega) e

theorem five_cycle : source 5 0=source 5 20 := by
  decide +kernel

/-- The inverse orbit through (1,1) modulo 5 has least period 20. -/
theorem period_twenty : Function.minimalPeriod (pull 5) (1,1) = 20 := by
  have turn : Function.IsPeriodicPt (pull 5) 20 (1,1) := five_cycle.symm
  have dv := turn.minimalPeriod_dvd
  have le := Nat.le_of_dvd (by decide : 0 < 20) dv
  have pos := Nat.pos_of_dvd_of_pos dv (by decide : 0 < 20)
  refine le_antisymm le (le_of_not_gt fun lt ↦ ?_)
  have no : ∀ i : Fin 20, 0 < i.val → source 5 i.val ≠ source 5 0 := by decide +kernel
  exact no ⟨_,lt⟩ pos (Function.isPeriodicPt_minimalPeriod (pull 5) (1,1))

theorem return_mod_five (n : ℕ) : source 5 n = source 5 0 ↔ 20 ∣ n := by
  change Function.IsPeriodicPt (pull 5) n (1,1) ↔ _
  rw [Function.isPeriodicPt_iff_minimalPeriod_dvd, period_twenty]

theorem distinct_before_twenty (lt : i < k) (small : k < 20) :
    source 5 i ≠ source 5 k := by
  have hk : k < Function.minimalPeriod (pull 5) (1,1) := by rwa [period_twenty]
  exact fun e ↦ lt.ne ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
    (lt.trans hk) hk).mp e)

theorem prime_gap (pr : p.Prime) (h : accept p u v g k) :
    k < if p=5 then 20 else 2*(p+1) := by
  split
  next e =>
    subst p
    exact lt_of_not_ge (fun le ↦ sources_unequal pr h (by decide : 0 < 20) le five_cycle)
  next ne =>
    let _ : Fact p.Prime := ⟨pr⟩
    have five : (5:ZMod p) ≠ 0 := by
      intro z
      have d := (ZMod.natCast_eq_zero_iff 5 p).mp (by norm_num;exact z)
      exact ne ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 5)).mp d)
    let I := Finset.range (k+1)
    have inj : Set.InjOn (source p) (↑I) := by
      intro i hi j hj eq
      have a := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have b := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rcases lt_trichotomy i j with l|l|l
      · exact (sources_unequal pr h l b eq).elim
      · exact l
      exact (sources_unequal pr h l a eq.symm).elim
    have sub : I.image (source p) ⊆ fan p ∪ (fan p).image (pull p) :=
      fun z hz ↦ by
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
        exact source_cover five j
    have count := (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add (fan_count (p:=p)) (Finset.card_image_le.trans fan_count)))
    rw [Finset.card_image_iff.mpr inj,Finset.card_range] at count
    omega

/-! ## Scale congruence -/

def testH (α β : ℕ) (δ : ℤ) := (β:ℤ)-α+2*δ

theorem h_formula {δ : ℤ} (a : Odd x) (b : Odd y)
    (det : (α:ℤ)*half y-(β:ℤ)*half x=δ) :
    testH α β δ=(α:ℤ)*y-(β:ℤ)*x := by
  have e := odd_shift a
  have f := odd_shift b
  zify at e f
  unfold testH
  linear_combination α*f - β*e - 2*det

theorem h_divides {δ : ℤ} (a : Odd x) (b : Odd y)
    (det : (α:ℤ)*half y-(β:ℤ)*half x=δ) :
    x.gcd y ∣ (testH α β δ).natAbs := by
  rw [h_formula a b det]
  have z : ((x.gcd y):ℤ) ∣ (α:ℤ)*y-(β:ℤ)*x :=
    dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right x y)) _)
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left x y)) _)
  exact Int.natAbs_dvd_natAbs.mpr z

def fault (u v g n : ℕ) :=
  testH (lin u v g n).1 (lin u v g n).2 (ribbon v g n)

def ray (u v g n : ℕ) := ((lin u v g n).2:ℤ)-(lin u v g n).1

theorem ray_next (n : ℕ) : ray u v g (n+1)=((lin u v g n).1:ℤ) := by
  simp only [ray,lin,Nat.cast_add]
  ring

theorem ray_add (n : ℕ) : ray u v g (n+2)=ray u v g n+ray u v g (n+1) := by
  rw [ray_next,ray_next]
  simp only [lin,ray]
  ring

theorem fault_ray (u v g n : ℕ) :
    fault u v g n=ray u v g n+(-1:ℤ)^n*(2*v*fee g) := by
  unfold fault testH ribbon ray
  ring

def scaleKey (u v g n : ℕ) : ℤ :=
  let α := (lin u v g n).1
  let β := (lin u v g n).2
  (g-2*((off g n).1:ℤ))*Nat.gcdA α β + (g-2*((off g n).2:ℤ))*Nat.gcdB α β

theorem row_dvd {α C : ℕ} (a : Odd x) (eq : g*half x=m*α+C) (d : H ∣ x) :
    (↑(g*H:ℕ):ℤ) ∣ 2*(m:ℤ)*α-((g:ℤ)-2*C) := by
  obtain ⟨j,h⟩ := d
  refine ⟨j,?_⟩
  have b := odd_shift a
  zify at h b eq
  push_cast
  linear_combination (g:ℤ)*h - 2*eq + (g:ℤ)*b

theorem scale_law (ox : Odd x) (oy : Odd y) (l : y < x)
    (mid : ∀ i ≤ k, ¬descent x y (i+1))
    (d : H ∣ Nat.gcd (st x y (k+1)).1 (st x y (k+1)).2) :
    (↑(firstDiv x y*H:ℕ):ℤ) ∣ 2*(size x y:ℤ)-
      scaleKey (width x y) (depth x y) (firstDiv x y) k := by
  obtain ⟨oa,ob⟩ := odd_states ox oy (k+1)
  have f := map_actual ox oy l mid
  let α := (lin (width x y) (depth x y) (firstDiv x y) k).1
  let β := (lin (width x y) (depth x y) (firstDiv x y) k).2
  have r := row_dvd oa f.left (d.trans (Nat.gcd_dvd_left ..))
  have s := row_dvd ob f.right (d.trans (Nat.gcd_dvd_right ..))
  have q := dvd_add (dvd_mul_of_dvd_left r (Nat.gcdA α β))
      (dvd_mul_of_dvd_left s (Nat.gcdB α β))
  have bz := Nat.gcd_eq_gcd_ab α β
  rw [show α.gcd β=1 from f.primitive.gcd_eq_one] at bz
  push_cast at bz
  convert q using 1 <;> try rfl
  unfold scaleKey
  dsimp only [α,β] at bz ⊢
  linear_combination (2*(size x y:ℤ))*bz

theorem hit_fault (hit : accept H u v g n) : (H:ℤ) ∣ fault u v g n := by
  obtain ⟨x,y,ox,oy,l,rfl,rfl,rfl,mid,dvd⟩ := hit
  obtain ⟨oa,ob⟩ := odd_states ox oy (n+1)
  have z := dvd.trans (h_divides oa ob (map_actual ox oy l mid).bill)
  exact Int.natAbs_dvd_natAbs.mp z

def scaleClass (u v g H n : ℕ) :=
  (((2:ℕ) : ZMod (g*H))⁻¹*(scaleKey u v g n : ZMod (g*H))).val

theorem in_class (ox : Odd x) (oy : Odd y) (l : y < x)
    (mid : ∀ i ≤ k, ¬descent x y (i+1))
    (d : H ∣ Nat.gcd (st x y (k+1)).1 (st x y (k+1)).2) :
    size x y % (firstDiv x y*H)=scaleClass (width x y) (depth x y) (firstDiv x y) H k := by
  let g := firstDiv x y
  have og : Odd g := by
    rw [show g=Nat.gcd x y from rfl]
    exact ox.of_dvd_nat (Nat.gcd_dvd_left ..)
  have oh : Odd H := (odd_states ox oy (k+1)).1.of_dvd_nat (d.trans (Nat.gcd_dvd_left ..))
  have inv := (ZMod.isUnit_iff_coprime 2 (g*H)).mpr (Nat.coprime_two_left.mpr (og.mul oh))
  have rel := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (scale_law ox oy l mid d)
  rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast,sub_eq_zero] at rel
  unfold scaleClass
  rw [←rel]
  have two : ((2:ℤ):ZMod (g*H))=((2:ℕ):ZMod (g*H)) := by norm_num
  rw [two,←mul_assoc,ZMod.inv_mul_of_unit _ inv,one_mul,ZMod.val_natCast]

def hasRun (u v g H k x y : ℕ) :=
  Odd x ∧ Odd y ∧ y < x ∧ width x y=u ∧ depth x y=v ∧ firstDiv x y=g ∧
  (∀ i ≤ k, ¬descent x y (i+1)) ∧ H ∣ Nat.gcd (st x y (k+1)).1 (st x y (k+1)).2

theorem run_class (h : hasRun u v g H k x y) :
    size x y % (g*H)=scaleClass u v g H k := by
  obtain ⟨ox,oy,l,rfl,rfl,rfl,mid,d⟩ := h
  exact in_class ox oy l mid d

theorem run_is_next (hp : 1 < H) (h : hasRun u v g H k x y) :
    descent x y (k+2) ∧ (∀ i ≤ k, ¬descent x y (i+1)) ∧
    ∀ i < k, Nat.gcd (st x y (i+1)).1 (st x y (i+1)).2=1 := by
  obtain ⟨a,b,_,_,_,_,mid,d⟩ := h
  obtain ⟨r,s⟩ := odd_states a b (k+1)
  refine ⟨?_,mid,fun _ l ↦ (unit_step (p:=H) a b mid l).1⟩
  by_contra no
  have z := (up_iff r s (lt_of_not_ge (mid _ le_rfl))).mp (lt_of_not_ge no)
  rw [z] at d
  exact hp.ne (Nat.eq_one_of_dvd_one d).symm

/-! ## Determinant sieve modulo 25 -/

def signedRow : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | j+1 => (-(signedRow j).2,-(signedRow j).1-(signedRow j).2)

def gapDet (i j : ℕ) : ℤ :=
  ((signedRow i).1-1)*(signedRow j).2 - ((signedRow j).1-1)*(signedRow i).2

theorem small_table : ∀ i j : Fin 20, 0 < i.val → i.val < j.val →
    (25:ℤ) ∣ gapDet i j →
      (i.val=1 ∧ j.val=3) ∨ (i.val=5 ∧ j.val=15) ∨ (i.val=11 ∧ j.val=17) := by
  decide +kernel

theorem sharp25_samples :
    sampleAt 25 29 1 7 5 186 ∧ sampleAt 25 29 1 7 6 1740 ∧ sampleAt 25 29 1 7 8 669 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem shift_row (i n : ℕ) :
    (signedRow i).1*ray u v g n+(signedRow i).2*ray u v g (n+1)=
    (-1:ℤ)^i*ray u v g (n+i) := by
  induction i generalizing n with
  | zero => simp [signedRow]
  | succ i ih =>
    have h := ih (n+1)
    rw [ray_add,show n+1+i=n+(i+1) by omega] at h
    rw [signedRow,pow_succ]
    dsimp only
    linear_combination -h

theorem row_test (d₀ : (H:ℤ) ∣ fault u v g n) (d₁ : (H:ℤ) ∣ fault u v g (n+i)) :
    (H:ℤ) ∣ ((signedRow i).1-1)*ray u v g n+(signedRow i).2*ray u v g (n+1) := by
  have b := dvd_sub (dvd_mul_of_dvd_right d₁ ((-1:ℤ)^i)) d₀
  rw [fault_ray,fault_ray,pow_add] at b
  have h := shift_row (u:=u) (v:=v) (g:=g) i n
  have eq : (-1:ℤ)^i*(-1:ℤ)^i=1 := by
    rcases neg_one_pow_eq_or ℤ i with w|w <;> rw [w] <;> norm_num
  convert b using 1 <;> try rfl
  linear_combination h - (-1:ℤ)^n*(2*v*fee g)*eq

theorem line_bezout (h : accept H u v g n) :
    ∃ a b : ℤ, a*ray u v g n+b*ray u v g (n+1)=1 := by
  obtain ⟨x,y,ox,oy,l,rfl,rfl,rfl,mid,_⟩ := h
  have f := (map_actual ox oy l mid).primitive
  let α := (lin (width x y) (depth x y) (firstDiv x y) n).1
  let β := (lin (width x y) (depth x y) (firstDiv x y) n).2
  have q := Nat.gcd_eq_gcd_ab α β
  rw [show α.gcd β=1 from f.gcd_eq_one] at q
  push_cast at q
  refine ⟨Nat.gcdB α β,Nat.gcdA α β+Nat.gcdB α β,?_⟩
  rw [ray_next,ray]
  dsimp only [α,β] at q ⊢
  linear_combination -q

theorem triple_det {j : ℕ} (h₀ : accept H u v g n)
    (h₁ : accept H u v g (n+i)) (h₂ : accept H u v g (n+j)) :
    (H:ℤ) ∣ gapDet i j := by
  obtain ⟨a,b,e⟩ := line_bezout h₀
  have h := hit_fault h₀
  have r := row_test h (hit_fault h₁)
  have s := row_test h (hit_fault h₂)
  have t := dvd_sub
    (dvd_mul_of_dvd_left r (a*(signedRow j).2-b*((signedRow j).1-1)))
    (dvd_mul_of_dvd_left s (a*(signedRow i).2-b*((signedRow i).1-1)))
  convert t using 1 <;> try rfl
  unfold gapDet
  linear_combination -(((signedRow i).1-1)*(signedRow j).2-((signedRow j).1-1)*(signedRow i).2)*e

theorem accept_smaller (h : accept H u v g n) (d : p ∣ H) : accept p u v g n := by
  obtain ⟨x,y,a,b,c,e,f,t,mid,w⟩ := h
  exact ⟨x,y,a,b,c,e,f,t,mid,d.trans w⟩

theorem table_offsets {j : ℕ} (d : 25 ∣ H) (hi : n < i) (hj : i < j)
    (h₀ : accept H u v g n) (h₁ : accept H u v g i) (h₂ : accept H u v g j) :
    (i-n=1 ∧ j-n=3) ∨ (i-n=5 ∧ j-n=15) ∨ (i-n=11 ∧ j-n=17) := by
  have top : j < 20 := prime_gap (by decide : Nat.Prime 5)
    (accept_smaller h₂ (dvd_trans (by decide : 5 ∣ 25) d))
  have det := triple_det (i:=i-n) (j:=j-n) h₀
    (by rwa [Nat.add_sub_of_le hi.le]) (by rwa [Nat.add_sub_of_le (by omega : n ≤ j)])
  exact small_table ⟨i-n,by omega⟩ ⟨j-n,by omega⟩ (by dsimp;omega)
    (by dsimp;omega) (dvd_trans (Int.natCast_dvd_natCast.mpr d) det)

theorem power_five (d : 25 ∣ H) {I : Finset ℕ}
    (h : ∀ i ∈ I, accept H u v g i) : I.card ≤ 3 := by
  by_contra! z
  let n := I.min' (Finset.card_pos.mp (by omega))
  have a : n ∈ I := Finset.min'_mem ..
  let J := I.erase n
  have ha : J.card+1=I.card := Finset.card_erase_add_one a
  let i := J.min' (Finset.card_pos.mp (by omega))
  have b : i ∈ J := Finset.min'_mem ..
  have r : i ∈ I := (Finset.mem_erase.mp b).2
  have ni : n < i := lt_of_le_of_ne (Finset.min'_le I i r) (Finset.mem_erase.mp b).1.symm
  have hb : (J.erase i).card+1=J.card := Finset.card_erase_add_one b
  have only (j : ℕ) (c : j ∈ J.erase i) :
      (i-n=1 ∧ j-n=3) ∨ (i-n=5 ∧ j-n=15) ∨ (i-n=11 ∧ j-n=17) := by
    obtain ⟨ji,t⟩ := Finset.mem_erase.mp c
    have ij : i < j := lt_of_le_of_ne (Finset.min'_le J j t) ji.symm
    exact table_offsets d ni ij (h _ a) (h _ r) (h _ (Finset.mem_erase.mp t).2)
  have last : (J.erase i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have A := only _ hx
    have B := only _ hy
    omega
  omega

theorem sharp25 :
    ∃ I : Finset ℕ, I.card=3 ∧ ∀ i ∈ I, accept 25 29 1 7 i := by
  obtain ⟨a,b,c⟩ := sharp25_samples
  refine ⟨{5,6,8},by decide +kernel,?_⟩
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact checked a
  · exact checked b
  · exact checked c

theorem except_five (big : 1 < H) (ne : H ≠ 5) {I : Finset ℕ}
    (h : ∀ i ∈ I, accept H u v g i) : I.card ≤ 4 := by
  have use (p : ℕ) (pr : p.Prime) (dv : p ∣ H) (np : p ≠ 5) : I.card ≤ 4 := by
    have q := lengths_at_prime pr (I:=I) (fun i a ↦ accept_smaller (h i a) dv)
    rw [if_neg np] at q
    exact q.trans (min_le_right ..)
  obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd (by omega : H ≠ 1)
  by_cases eq : p=5
  · subst p
    obtain ⟨t,rfl⟩ := dv
    obtain ⟨q,hq,w⟩ := Nat.exists_prime_and_dvd (by omega : t ≠ 1)
    by_cases q5 : q=5
    · subst q
      have d : 25 ∣ 5*t := Nat.mul_dvd_mul (dvd_refl 5) w
      exact (power_five d h).trans (by decide)
    exact use q hq (dvd_mul_of_dvd_right w _) q5
  exact use p pr dv eq

def allowance (H : ℕ) := if H=5 then 5 else if 3 ∣ H ∨ 25 ∣ H then 3 else 4

theorem refined_bound (hp : 1 < H) {I : Finset ℕ}
    (h : ∀ i ∈ I, accept H u v g i) : I.card ≤ allowance H := by
  unfold allowance
  split
  next _ => exact common_terminal hp h
  next e =>
    split
    next t =>
      rcases t with d|d
      · exact only_line (by decide : Nat.Prime 3) (fun i a ↦ accept_smaller (h i a) d)
      exact power_five d h
    next _ => exact except_five hp e h

/-- Extensional finite set. This definition does not require a bound on the scale. -/
noncomputable def exactLengths (u v g H : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (max 20 (2*(H+1)))).filter (accept H u v g)

theorem lengths_iff (hp : 1 < H) : k ∈ exactLengths u v g H ↔ accept H u v g k := by
  classical
  rw [exactLengths,Finset.mem_filter,Finset.mem_range]
  refine and_iff_right_of_imp ?_
  intro t
  obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd (by omega : H ≠ 1)
  have f := prime_gap pr (accept_smaller t dv)
  have := Nat.le_of_dvd (by omega : 0 < H) dv
  split at f <;> omega

theorem list_bound (hp : 1 < H) (u v g : ℕ) :
    (exactLengths u v g H).card ≤ allowance H :=
  refined_bound hp (fun _ e ↦ (lengths_iff hp).mp e)

theorem finite_cover (hp : 1 < H) (u v g : ℕ) :
    let I := exactLengths u v g H
    let R := I.image (scaleClass u v g H)
    R.card ≤ I.card ∧ I.card ≤ allowance H ∧
    ∀ k x y, hasRun u v g H k x y → k ∈ I ∧ size x y % (g*H) ∈ R := by
  refine ⟨Finset.card_image_le,list_bound hp u v g,?_⟩
  intro k x y h
  have t := (lengths_iff hp).mpr (show accept H u v g k from ⟨x,y,h⟩)
  exact ⟨t,Finset.mem_image.mpr ⟨k,t,(run_class h).symm⟩⟩

end RayRuns
