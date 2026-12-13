import RayBase

/-! # Inverse orbits, affine lines and two signed conics -/

namespace RayRuns
set_option autoImplicit false
set_option maxHeartbeats 6900000
set_option maxRecDepth 38000

variable {x y a b u v p n i t X Y U V q k d g m r s B A Z W M G L K C D h f j α β w H : ℕ}
variable {F : Type} [Field F]

def signAt (i : ℕ) := (-1:ℤ)^i

def form5 (z : F × F) := z.1^2+z.1*z.2-z.2^2

def cross5 (d z : F × F) := d.1*z.2-d.2*z.1

def polar5 (d z : F × F) := 2*d.1*z.1+d.1*z.2+d.2*z.1-2*d.2*z.2

theorem along {d z w : F × F} (nz : d.1 ≠ 0 ∨ d.2 ≠ 0)
    (same : cross5 d z=cross5 d w) :
    ∃ t : F, z.1=w.1+t*d.1 ∧ z.2=w.2+t*d.2 := by
  unfold cross5 at same
  rcases nz with h|h
  · refine ⟨(z.1-w.1)/d.1,?_,?_⟩
    · field_simp
      ring
    field_simp
    linear_combination same
  refine ⟨(z.2-w.2)/d.2,?_,?_⟩
  · field_simp
    linear_combination -same
  field_simp
  ring

theorem no_flat {d w : F × F} (five : (5:F) ≠ 0) (nz : d.1 ≠ 0 ∨ d.2 ≠ 0)
    (u : form5 w ≠ 0) (v : form5 d=0) : polar5 d w ≠ 0 := by
  intro z
  have det : polar5 d w ^ 2 - 4*form5 d*form5 w=5*(cross5 d w)^2 := by
    unfold polar5 form5 cross5
    ring
  rw [z,v] at det
  have c : cross5 d w = 0 := by
    have e : 5*(cross5 d w)^2=0 := by rw [←det];ring
    by_contra h
    exact (mul_ne_zero five (pow_ne_zero 2 h)) e
  obtain ⟨t,a,b⟩ := along (d:=d) (z:=w) (w:=(0,0)) nz
    (by rw [c];simp [cross5])
  apply u
  change w.1=0+t*d.1 at a
  change w.2=0+t*d.2 at b
  rw [form5,a,b]
  unfold form5 at v
  linear_combination t^2*v

def mate5 (d w : F × F) :=
  (w.1+(-polar5 d w/form5 d)*d.1,w.2+(-polar5 d w/form5 d)*d.2)

theorem at_most_two {d z w : F × F} (five : (5:F) ≠ 0)
    (nz : d.1 ≠ 0 ∨ d.2 ≠ 0) (u : form5 w ≠ 0)
    (norm : form5 z=form5 w) (same : cross5 d z=cross5 d w) :
    z=w ∨ z=mate5 d w := by
  obtain ⟨t,a,b⟩ := along nz same
  have f : t*(polar5 d w+t*form5 d)=0 := by
    rw [form5,a,b] at norm
    unfold polar5 form5
    unfold form5 at norm
    linear_combination norm
  rcases mul_eq_zero.mp f with rfl|e
  · exact Or.inl (Prod.ext (by simpa using a) (by simpa using b))
  have p : form5 d ≠ 0 := by
    intro h
    rw [h,mul_zero,add_zero] at e
    exact no_flat five nz u h e
  have val : t= -polar5 d w/form5 d := (eq_div_iff p).mpr (by linear_combination e)
  rw [val] at a b
  exact Or.inr (Prod.ext a b)

def accept (p u v g k : ℕ) :=
  ∃ x y, Odd x ∧ Odd y ∧ y < x ∧ width x y=u ∧ depth x y=v ∧ firstDiv x y=g ∧
    (∀ i ≤ k, ¬descent x y (i+1)) ∧ p ∣ Nat.gcd (st x y (k+1)).1 (st x y (k+1)).2

def pull (p : ℕ) (z : ZMod p × ZMod p) := (z.2-z.1,z.1)

def source (p k : ℕ) : ZMod p × ZMod p := (pull p)^[k] (1,1)

def atUnit (p x y i : ℕ) : ZMod p × ZMod p :=
  (↑(st x y (i+1)).1+1,↑(st x y (i+1)).2+1)

theorem at_end (dvd : p ∣ Nat.gcd (st x y (k+1)).1 (st x y (k+1)).2) :
    atUnit p x y k=(1,1) := by
  have a := dvd.trans (Nat.gcd_dvd_left ..)
  have b := dvd.trans (Nat.gcd_dvd_right ..)
  rw [atUnit,(ZMod.natCast_eq_zero_iff ..).mpr a,(ZMod.natCast_eq_zero_iff ..).mpr b,
    zero_add]

theorem unit_step (ox : Odd x) (oy : Odd y)
    (mid : ∀ j ≤ k, ¬descent x y (j+1)) (l : i < k) :
    Nat.gcd (st x y (i+1)).1 (st x y (i+1)).2=1 ∧
    atUnit p x y i=pull p (atUnit p x y (i+1)) := by
  let a := (st x y (i+1)).1
  let b := (st x y (i+1)).2
  obtain ⟨oa,ob⟩ := odd_states ox oy (i+1)
  have one : a.gcd b=1 :=
    (up_iff oa ob (lt_of_not_ge (mid i l.le))).mp (lt_of_not_ge (mid (i+1) l))
  refine ⟨one,?_⟩
  change ((a:ZMod p)+1,(b:ZMod p)+1)=(↑(output a b)+1-((b:ZMod p)+1),(b:ZMod p)+1)
  rw [output,one,Nat.div_one]
  push_cast
  ring_nf

theorem suffix_source (ox : Odd x) (oy : Odd y)
    (mid : ∀ j ≤ k, ¬descent x y (j+1))
    (dvd : p ∣ Nat.gcd (st x y (k+1)).1 (st x y (k+1)).2)
    (e : i+n=k) : atUnit p x y i=source p n := by
  induction n generalizing i with
  | zero =>
    rw [add_zero] at e
    subst i
    exact at_end dvd
  | succ n ih =>
    rw [(unit_step (p:=p) ox oy mid (show i < k by omega)).2,
        ih (i:=i+1) (by omega),source,source,Function.iterate_succ_apply']

theorem source_separates (pr : p.Prime) (h : accept p u v g k)
    (le : i < k) : source p i ≠ source p k := by
  obtain ⟨x,y,ox,oy,_,_,_,_,mid,dvd⟩ := h
  intro eq
  have q : Function.Injective (pull p) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    simp only [pull,Prod.mk.injEq] at e
    obtain ⟨t,rfl⟩ := e
    exact Prod.ext rfl (sub_left_inj.mp t)
  have r : source p (k-i)=(1,1) := by
    rw [source,source,show k=i+(k-i) by omega,Function.iterate_add_apply] at eq
    exact (q.iterate i) eq.symm
  have z := (suffix_source ox oy mid dvd (show i+(k-i)=k by omega)).trans r
  simp only [atUnit,Prod.mk.injEq,add_eq_right,ZMod.natCast_eq_zero_iff] at z
  have d := Nat.dvd_gcd z.1 z.2
  rw [(unit_step (p:=p) ox oy mid le).1] at d
  exact pr.ne_one (Nat.eq_one_of_dvd_one d)

def lineDir (p u v g : ℕ) : ZMod p × ZMod p :=
  (↑(g*v:ℕ),↑(u+v:ℕ))

theorem back_form (p i : ℕ) [Fact p.Prime] : form5 (source p i)=((-1:ℤ)^i:ℤ) := by
  induction i with
  | zero =>
    simp [form5,source]
  | succ i ih =>
    have e : source p (i+1)=pull p (source p i) := Function.iterate_succ_apply' ..
    rw [e,pow_succ,Int.cast_mul,←ih,Int.cast_neg,Int.cast_one]
    unfold form5 pull
    dsimp only
    ring

theorem on_line [Fact p.Prime] (pr : p.Prime) (h : accept p u v g n) :
    ((lineDir p u v g).1 ≠ 0 ∨ (lineDir p u v g).2 ≠ 0) ∧
    cross5 (lineDir p u v g) (source p n) = ↑(2*v*fee g:ℕ) := by
  obtain ⟨x,y,ox,oy,l,rfl,rfl,rfl,mid,dvd⟩ := h
  have z := map_actual (k:=0) ox oy l (fun i a ↦ mid i (by omega))
  constructor
  · by_contra! h
    obtain ⟨r,s⟩ := h
    unfold lineDir at r s
    dsimp only at r s
    have d := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff ..).mp r)
      ((ZMod.natCast_eq_zero_iff ..).mp s)
    have cp : Nat.gcd (firstDiv x y*depth x y) (width x y+depth x y)=1 :=
      z.primitive.gcd_eq_one
    rw [cp] at d
    exact pr.ne_one (Nat.eq_one_of_dvd_one d)
  have f := z.bill
  simp only [lin,ribbon,pow_zero,one_mul] at f
  obtain ⟨a,b⟩ := odd_states ox oy 1
  have c := odd_shift a
  have d := odd_shift b
  have e : (↑(firstDiv x y*depth x y:ℕ):ℤ)*((st x y 1).2+1:ℤ)-
      (↑(width x y+depth x y:ℕ):ℤ)*((st x y 1).1+1:ℤ)=↑(2*depth x y*fee (firstDiv x y):ℕ) := by
    zify at c d
    push_cast at f ⊢
    linear_combination 2*f - (firstDiv x y:ℤ)*depth x y*d + ((width x y:ℤ)+depth x y)*c
  have e' := congrArg (fun z : ℤ ↦ (z : ZMod p)) e
  rw [←suffix_source ox oy mid dvd (show 0+n=n by omega)]
  simp only [cross5,lineDir,atUnit]
  push_cast at e' ⊢
  exact e'

theorem separated (pr : p.Prime) {I : Finset ℕ}
    (h : ∀ i ∈ I, accept p u v g i) : Set.InjOn (source p) (↑I) := by
  intro i hi j hj e
  rcases lt_trichotomy i j with l|l|l
  · exact (source_separates pr (h j hj) l e).elim
  · exact l
  exact (source_separates pr (h i hi) l e.symm).elim

theorem only_line (pr : p.Prime) {I : Finset ℕ}
    (h : ∀ i ∈ I, accept p u v g i) : I.card ≤ p := by
  let _ : Fact p.Prime := ⟨pr⟩
  by_cases ne : I.Nonempty
  · obtain ⟨j,t⟩ := ne
    let d := lineDir p u v g
    let w := source p j
    let f (z : ZMod p) := (w.1+z*d.1,w.2+z*d.2)
    obtain ⟨nz,c⟩ := on_line pr (h j t)
    have sub : I.image (source p) ⊆ Finset.univ.image f := by
      intro z e
      obtain ⟨i,a,rfl⟩ := Finset.mem_image.mp e
      obtain ⟨r,eq₁,eq₂⟩ := along nz ((on_line pr (h i a)).2.trans c.symm)
      exact Finset.mem_image.mpr ⟨r,Finset.mem_univ _,Prod.ext eq₁.symm eq₂.symm⟩
    rw [←Finset.card_image_iff.mpr (separated pr h)]
    apply (Finset.card_le_card sub).trans
    apply Finset.card_image_le.trans
    rw [Finset.card_univ,ZMod.card]
  rw [Finset.not_nonempty_iff_eq_empty.mp ne]
  simp

theorem two_signs (pr : p.Prime) (exception : p ≠ 5) {I : Finset ℕ}
    (h : ∀ i ∈ I, accept p u v g i)
    (eq : ∀ i ∈ I, ∀ j ∈ I, signAt i=signAt j) : I.card ≤ 2 := by
  let _ : Fact p.Prime := ⟨pr⟩
  have five : (5:ZMod p) ≠ 0 := by
    intro z
    have d := (ZMod.natCast_eq_zero_iff 5 p).mp (by norm_num;exact z)
    exact exception ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 5)).mp d)
  by_cases ne : I.Nonempty
  · obtain ⟨j,t⟩ := ne
    let w := source p j
    let d := lineDir p u v g
    obtain ⟨nz,c⟩ := on_line pr (h j t)
    have yn : form5 (source p j) ≠ 0 := by
      rw [back_form,Int.cast_pow,Int.cast_neg,Int.cast_one]
      exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have sub : I.image (source p) ⊆ {w,mate5 d w} := by
      intro z e
      obtain ⟨i,a,rfl⟩ := Finset.mem_image.mp e
      have norm : form5 (source p i)=form5 (source p j) := by
        rw [back_form,back_form]
        exact congrArg (fun z : ℤ ↦ (z : ZMod p)) (eq i a j t)
      rw [Finset.mem_insert,Finset.mem_singleton]
      exact at_most_two five nz yn norm ((on_line pr (h i a)).2.trans c.symm)
    rw [←Finset.card_image_iff.mpr (separated pr h)]
    exact (Finset.card_le_card sub).trans
      ((Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton]))
  rw [Finset.not_nonempty_iff_eq_empty.mp ne]
  simp

theorem lengths_at_prime (pr : p.Prime) {I : Finset ℕ}
    (h : ∀ i ∈ I, accept p u v g i) :
    I.card ≤ if p=5 then 5 else min p 4 := by
  split
  next e =>
    exact (only_line pr h).trans e.le
  next e =>
    refine le_min (only_line pr h) ?_
    let J (s : ℤ) := I.filter fun i ↦ signAt i=s
    have cost (s : ℤ) : (J s).card ≤ 2 := by
      refine two_signs pr e (fun i a ↦ h i (Finset.mem_filter.mp a).1) ?_
      intro i a j b
      exact (Finset.mem_filter.mp a).2.trans (Finset.mem_filter.mp b).2.symm
    have cover : I ⊆ J 1 ∪ J (-1) := by
      intro i d
      rcases neg_one_pow_eq_or ℤ i with w|w
      · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨d,w⟩))
      exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨d,w⟩))
    exact (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add (cost _) (cost _)))

theorem common_terminal (hp : 1 < H) {I : Finset ℕ} (h : ∀ i ∈ I, accept H u v g i) :
    I.card ≤ 5 := by
  obtain ⟨p,pr,d⟩ := Nat.exists_prime_and_dvd (by omega : H ≠ 1)
  have f (i : ℕ) (e : i ∈ I) : accept p u v g i := by
    obtain ⟨x,y,a,b,c,r,s,t,gap,z⟩ := h i e
    exact ⟨x,y,a,b,c,r,s,t,gap,d.trans z⟩
  have := lengths_at_prime pr f
  split at this <;> omega

end RayRuns
