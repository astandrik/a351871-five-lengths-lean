import RayRealize

/-! # A decidable classification, including the bounded case -/

namespace RayRuns
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 38000

variable {u v g H k m n p i j t x y a b r q : ℕ}

/-- A direct trial with an optional exact terminal label.
    The initial gcd and the strict rise bound are tested first. -/
def trial (exactEnd : Bool) (u v g H k m : ℕ) : Prop :=
  let x := 2*(m*u)-1
  let y := 2*(m*v)-1
  0 < m ∧ m*(g*v-(u+v)) < fee g ∧
  g ∣ y ∧ Nat.gcd x y = g ∧ 0 < v ∧ v < u ∧ u.Coprime v ∧
  (∀ i : Fin (k+1), ¬descent x y (i.val+1)) ∧ H ∣ label x y (k+1) ∧
  (exactEnd=true → label x y (k+1)=H)

instance trialDec (b : Bool) (u v g H k m : ℕ) : Decidable (trial b u v g H k m) := by
  unfold trial
  dsimp only
  infer_instance

def search (b : Bool) (u v g H k : ℕ) : Prop :=
  ∃ m : Fin (fee g), trial b u v g H k m.val

instance searchDec (b : Bool) (u v g H k : ℕ) : Decidable (search b u v g H k) := by
  unfold search
  infer_instance

def witness (b : Bool) (u v g H k m : ℕ) : Prop :=
  OnRay u v g H k m ∧ (b=true → label (2*(m*u)-1) (2*(m*v)-1) (k+1)=H)

theorem trial_iff {b : Bool} (big : 1 < H) (down : u+v < g*v) :
    trial b u v g H k m ↔ witness b u v g H k m := by
  unfold trial
  dsimp only
  constructor
  · rintro ⟨mp,_,_,eq,vp,lt,co,rise,d,last⟩
    obtain ⟨a,c,l,_,_,_⟩ := raise_start mp vp lt co
    refine ⟨⟨mp,vp,lt,co,(block_iff big).mpr ?_⟩,last⟩
    exact ⟨a,c,l,rfl,rfl,eq,fun i hi ↦ rise ⟨i,by omega⟩,d⟩
  rintro ⟨h,last⟩
  have bound := (scale_bound h).resolve_right (not_le_of_gt down)
  obtain ⟨mp,vp,lt,co,_,_,_,eq,rise,_,d⟩ := h
  exact ⟨mp,bound,eq ▸ Nat.gcd_dvd_right _ _,eq,vp,lt,co,
    fun i ↦ not_le_of_gt (rise _ (Nat.le_of_lt_succ i.isLt)),d,last⟩

theorem finite_test {b : Bool} (big : 1 < H) (down : u+v < g*v) :
    search b u v g H k ↔ ∃ m : ℕ, witness b u v g H k m := by
  constructor
  · rintro ⟨m,e⟩
    exact ⟨_,(trial_iff big down).mp e⟩
  rintro ⟨m,h⟩
  have z := (scale_bound h.1).resolve_right (not_le_of_gt down)
  have low := Nat.le_mul_of_pos_right m (Nat.sub_pos_of_lt down)
  exact ⟨⟨m,by omega⟩,(trial_iff big down).mpr h⟩

theorem finite_membership (big : 1 < H) (down : u+v < g*v) :
    k ∈ exactLengths u v g H ↔ search false u v g H k := by
  rw [membership big,finite_test big down]
  simp [witness]

instance eligibleDec (u v g : ℕ) : Decidable (Eligible u v g) :=
  decidable_of_iff (0 < v ∧ v < u ∧ u.Coprime v ∧ g ∣ u-v ∧ 5 ∣ u ∧
    (g%30=7 ∨ (g%30=17 ∧ 3 ∣ v))) (by
      constructor
      · rintro ⟨a,b,c,d,e,f⟩
        exact ⟨a,b,c,d,e,f⟩
      rintro ⟨a,b,c,d,e,f⟩
      exact ⟨a,b,c,d,e,f⟩)

/-- A finite predicate for each of the two versions of the five-length test. -/
def criterion (b : Bool) (u v g H : ℕ) : Prop :=
  H=5 ∧ Eligible u v g ∧ (g*v ≤ u+v ∨ ∀ k ∈ fiveSet, search b u v g H k)

instance criterionDec (b : Bool) (u v g H : ℕ) : Decidable (criterion b u v g H) := by
  unfold criterion
  infer_instance

theorem test_correct (b : Bool) (big : 1 < H) :
    criterion b u v g H ↔ ∀ k ∈ fiveSet, ∃ m, witness b u v g H k m := by
  constructor
  · rintro ⟨rfl,h,z⟩ k hk
    by_cases d : g*v ≤ u+v
    · obtain ⟨a,step,_,_,w⟩ := build_progressions h d k hk
      exact ⟨_,(w 0).1,fun _ ↦ (w 0).2⟩
    exact (finite_test big (lt_of_not_ge d)).mp ((z.resolve_left d) k hk)
  intro w
  have sub : fiveSet ⊆ exactLengths u v g H := by
    intro k hk
    obtain ⟨m,h,_⟩ := w k hk
    exact (membership big).mpr ⟨m,h⟩
  have low := Finset.card_le_card sub
  have high := common_terminal (u:=u) (v:=v) (g:=g) big (I:=exactLengths u v g H)
    (fun _ z ↦ (lengths_iff big).mp z)
  have eq : (exactLengths u v g H).card=5 :=
    le_antisymm high ((show 5 ≤ fiveSet.card by decide +kernel).trans low)
  obtain ⟨e,h,_⟩ := necessary big eq
  refine ⟨e,h,?_⟩
  rcases le_or_gt (g*v) (u+v) with l|l
  · exact Or.inl l
  exact Or.inr (fun k hk ↦ (finite_test big l).mpr (w k hk))

theorem classification (big : 1 < H) :
    (exactLengths u v g H).card=5 ↔ criterion false u v g H := by
  rw [test_correct _ big]
  simp only [witness,Bool.false_eq_true,false_implies,and_true]
  constructor
  · intro n k hk
    exact (membership big).mp (by rw [(necessary big n).2.2];exact hk)
  intro w
  have sub : fiveSet ⊆ exactLengths u v g H := fun k h ↦ (membership big).mpr (w k h)
  exact le_antisymm (common_terminal big (fun _ z ↦ (lengths_iff big).mp z))
    ((show 5 ≤ fiveSet.card by decide +kernel).trans (Finset.card_le_card sub))

theorem exact_test :
    (∀ k ∈ fiveSet, ∃ m, ExactRun5 u v g k m) ↔ criterion true u v g 5 := by
  rw [test_correct _ (by decide : 1 < 5)]
  simp [ExactRun5,witness]

/-! ## The printed cutoff and the two versions of the cardinality test -/

theorem cutoff (g delta m : ℕ) (d : 0 < delta) :
    m * delta < fee g ↔ m ≤ ((g-1)*(g+2)-1)/(2*delta) ∧ 0 < (g-1)*(g+2) := by
  have he : Even ((g-1)*(g+2)) := by
    rw [Nat.even_mul]
    simp only [Nat.even_iff]
    omega
  rw [Nat.le_div_iff_mul_le (by omega : 0 < 2*delta)]
  unfold fee
  rw [show m*(2*delta)=2*(m*delta) by ring]
  rw [Nat.even_iff] at he
  omega

theorem finite_literal (b : Bool) (big : 1 < H) (down : u+v < g*v) :
    search b u v g H k ↔
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ ((g-1)*(g+2)-1)/(2*(g*v-(u+v))) ∧
        (2*m*v)%g = 1%g ∧
        OnRay u v g H k m ∧
        (b=true → Nat.gcd (st (2*(m*u)-1) (2*(m*v)-1) (k+1)).1
          (st (2*(m*u)-1) (2*(m*v)-1) (k+1)).2=H) := by
  rw [finite_test big down]
  constructor
  · rintro ⟨m,h,last⟩
    have d := Nat.sub_pos_of_lt down
    have a := (scale_bound h).resolve_right (not_le_of_gt down)
    have bound := ((cutoff g _ m d).mp a).1
    have eq : Nat.gcd (2*(m*u)-1) (2*(m*v)-1)=g := h.2.2.2.2.2.2.2.1
    have y : g ∣ 2*m*v-1 := by
      rw [mul_assoc]
      exact eq ▸ Nat.gcd_dvd_right _ _
    have pos := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) h.1) h.2.1
    exact ⟨m,h.1,bound,((Nat.modEq_iff_dvd' pos).mpr y).symm,h,last⟩
  rintro ⟨m,_,_,_,h,last⟩
  exact ⟨m,h,last⟩

theorem criterion_cardinality (b : Bool) (big : 1 < H) :
    criterion b u v g H ↔
    ∃ S : Finset ℕ, S.card = 5 ∧
      ∀ k, k ∈ S ↔ ∃ m, OnRay u v g H k m ∧
          (b=true → label (2*(m*u)-1) (2*(m*v)-1) (k+1)=H) := by
  rw [test_correct b big]
  constructor
  · intro f
    have sub : fiveSet ⊆ exactLengths u v g H :=
      fun i hi ↦ (membership big).mpr (by
        obtain ⟨j,h,_⟩ := f i hi
        exact ⟨j,h⟩)
    have high : (exactLengths u v g H).card ≤ 5 :=
      common_terminal big (fun _ z ↦ (lengths_iff big).mp z)
    have eq : fiveSet = exactLengths u v g H := Finset.eq_of_subset_of_card_le sub
        (high.trans (by decide +kernel))
    refine ⟨fiveSet,by decide +kernel,fun i ↦ ⟨f i,?_⟩⟩
    rintro ⟨m,h,_⟩
    rw [eq]
    exact (membership big).mpr ⟨m,h⟩
  rintro ⟨S,card,iff⟩
  have sub : S ⊆ exactLengths u v g H := by
    intro i hi
    obtain ⟨m,h,_⟩ := (iff i).mp hi
    exact (membership big).mpr ⟨m,h⟩
  have high : (exactLengths u v g H).card ≤ 5 :=
    common_terminal big (fun _ z ↦ (lengths_iff big).mp z)
  have eq := Finset.eq_of_subset_of_card_le sub (high.trans card.ge)
  have e : (exactLengths u v g H).card = 5 := eq ▸ card
  rw [(necessary big e).2.2] at eq
  intro i hi
  exact (iff i).mp (eq.symm ▸ hi)

/-! ## The five lifts in Section 5

Here (u,v,g) = (65,2,7), q = 9 and m = 2+7t. Varying t by
5 * (3*7*23*47) keeps every other relevant prime residue fixed.
We test the actual labels as well as both shifted states. -/

theorem lift_data :
    Eligible 65 2 7 ∧ 7*2 < 65+2 ∧
    obstruction 65 2 7 0 = -161 ∧ obstruction 65 2 7 1 = -94 ∧
    obstruction 65 2 7 2 = -175 := by
  decide +kernel

theorem lift_residues : ∀ j : Fin 5,
    let t := 1+113505*j.val
    let m := 9+794535*j.val
    let x := 2*(m*65)-1
    let y := 2*(m*2)-1
    m = 2+7*t ∧ t%(3*7*23*47) = 1 ∧ t%25 = 1+5*j.val ∧
      atUnit 5 x y 0 = source 5 2 ∧
      (atUnit 25 x y 0 = source 25 2 ↔ j.val=1) := by
  decide +kernel

theorem full_lifts : ∀ j : Fin 5,
    let m := 9+794535*j.val
    let x := 2*(m*65)-1
    let y := 2*(m*2)-1
    let h := if j.val=1 then 25 else 5
    sampleAt h 65 2 7 2 m ∧ label x y 0=7 ∧ label x y 1=1 ∧
      label x y 2=1 ∧ label x y 3=h := by
  decide +kernel

/-- All five scales give length two with divisibility, only four give equality. -/
theorem lift_witnesses (j : Fin 5) :
    OnRay 65 2 7 5 2 (9+794535*j.val) ∧
      (ExactRun5 65 2 7 2 (9+794535*j.val) ↔ j.val ≠ 1) := by
  let m := 9+794535*j.val
  let x := 2*(m*65)-1
  let y := 2*(m*2)-1
  obtain ⟨sample,eq,_,_,last⟩ := full_lifts j
  obtain ⟨ox,oy,l,_,_,_,mid,_⟩ := sample
  have d : 5 ∣ label x y 3 := by
    change label x y 3 = (if j.val=1 then 25 else 5) at last
    rw [last]
    split <;> decide
  have hit : OnRay 65 2 7 5 2 m := by
    refine ⟨by unfold m;omega,by decide,by decide,by decide,(block_iff (by decide)).mpr ?_⟩
    exact ⟨Nat.odd_iff.mpr ox,Nat.odd_iff.mpr oy,l,rfl,rfl,eq,
      fun i hi ↦ mid ⟨i,by omega⟩,d⟩
  refine ⟨hit,?_⟩
  change OnRay 65 2 7 5 2 m ∧ label x y 3=5 ↔ j.val ≠ 1
  rw [and_iff_right hit,last]
  split <;> omega

/-! ## The three rays at the strict bound of Section 6 -/

theorem margin :
    (∀ v ∈ ({166,536,7936} : Finset ℕ),
      let x := 2*(702*(36*v-1))-1
      let y := 2*(702*v)-1
      x.gcd y=37 ∧ output x y=y) := by
  decide +kernel

theorem bounded_five : exactLengths 5975 166 37 5=fiveSet := by
  have a : sampleAt 5 5975 166 37 2 73 := by decide +kernel
  have b : sampleAt 5 5975 166 37 6 480 := by decide +kernel
  have c : sampleAt 5 5975 166 37 10 147 := by decide +kernel
  have d : sampleAt 5 5975 166 37 14 369 := by decide +kernel
  have e : sampleAt 5 5975 166 37 18 591 := by decide +kernel
  have hp : 1 < 5 := by decide
  apply five_of_witnesses
  intro i hi
  rw [←membership hp]
  simp only [fiveSet,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact concrete_mem a hp
  · exact concrete_mem b hp
  · exact concrete_mem c hp
  · exact concrete_mem d hp
  · exact concrete_mem e hp

theorem no_six : 6 ∉ exactLengths 19295 536 37 5 := by
  rw [finite_membership (by decide : 1 < 5) (by decide)]
  decide +kernel

theorem bounded_four : exactLengths 19295 536 37 5={2,10,14,18} := by
  have hp : 1 < 5 := by decide
  have sub : ({2,10,14,18} : Finset ℕ) ⊆ exactLengths 19295 536 37 5 := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact concrete_mem (m:=443) (by decide +kernel) hp
    · exact concrete_mem (m:=147) (by decide +kernel) hp
    · exact concrete_mem (m:=369) (by decide +kernel) hp
    · exact concrete_mem (m:=591) (by decide +kernel) hp
  have upper : (exactLengths 19295 536 37 5).card ≤ 5 := list_bound hp 19295 536 37
  have ne : (exactLengths 19295 536 37 5).card ≠ 5 := by
    intro e
    have := (necessary hp e).2.2
    exact no_six (by rw [this];decide +kernel)
  exact (Finset.eq_of_subset_of_card_le sub (by
    have : ({2,10,14,18} : Finset ℕ).card=4 := by decide
    omega)).symm

/-- A third ray with the same bound 701 separates divisibility by 5
    from the requirement that the terminal label equal 5. -/
theorem six_with_fifteen :
    sampleAt 15 285695 7936 37 6 295 := by decide +kernel

theorem bounded_multiple : exactLengths 285695 7936 37 5=fiveSet := by
  have hp : 1 < 5 := by decide
  apply five_of_witnesses
  intro i hi
  rw [←membership hp]
  simp only [fiveSet,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact concrete_mem (m:=73) (by decide +kernel) hp
  · exact (lengths_iff hp).mpr (accept_smaller (checked six_with_fifteen) (by decide))
  · exact concrete_mem (m:=147) (by decide +kernel) hp
  · exact concrete_mem (m:=369) (by decide +kernel) hp
  · exact concrete_mem (m:=591) (by decide +kernel) hp

theorem six_not_exact : ¬∃ m, ExactRun5 285695 7936 37 6 m := by
  have h : ¬ search true 285695 7936 37 5 6 := by decide +kernel
  rintro ⟨m,e,f⟩
  exact h ((finite_test (by decide) (by decide)).mpr ⟨m,e,fun _ ↦ f⟩)

theorem exact_at_others {u v : ℕ} (a : ℕ)
    (h : sampleAt 5 u v 37 2 a) (pos : 0 < a)
    (b : sampleAt 5 u v 37 10 147) (c : sampleAt 5 u v 37 14 369)
    (d : sampleAt 5 u v 37 18 591) :
    ∀ k ∈ ({2,10,14,18} : Finset ℕ), ∃ m, ExactRun5 u v 37 k m := by
  have aux {k m : ℕ} (mp : 0 < m) (t : sampleAt 5 u v 37 k m) :
      ExactRun5 u v 37 k m := by
    obtain ⟨ox,oy,l,hw,hd,hg,mid,last⟩ := t
    let x := 2*(m*u)-1
    let y := 2*(m*v)-1
    have xo : Odd x := Nat.odd_iff.mpr ox
    have yo : Odd y := Nat.odd_iff.mpr oy
    have e := width_depth xo yo l
    have vp := depth_pos x yo
    have cp := width_norm xo y
    rw [show width x y=u from hw,show depth x y=v from hd] at e cp
    rw [show depth x y=v from hd] at vp
    exact ⟨⟨mp,vp,e,cp,(block_iff (by decide)).mpr
      ⟨xo,yo,l,rfl,rfl,hg,fun i hi ↦ mid ⟨i,by omega⟩,dvd_of_eq last.symm⟩⟩,last⟩
  intro k hk
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl
  · exact ⟨a,aux pos h⟩
  · exact ⟨147,aux (by decide) b⟩
  · exact ⟨369,aux (by decide) c⟩
  · exact ⟨591,aux (by decide) d⟩

theorem bounded_exact_four :
    ∀ k : ℕ, (∃ m, ExactRun5 285695 7936 37 k m) ↔ k ∈ ({2,10,14,18} : Finset ℕ) := by
  intro k
  constructor
  · rintro ⟨m,h⟩
    have inS := (membership (by decide : 1 < 5)).mpr ⟨m,h.1⟩
    rw [bounded_multiple] at inS
    have ne : k ≠ 6 := by rintro rfl;exact six_not_exact ⟨m,h⟩
    simp only [fiveSet,Finset.mem_insert,Finset.mem_singleton] at inS ⊢
    omega
  exact exact_at_others 73 (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) k

end RayRuns
