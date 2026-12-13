import RaySplit

/-! # Statements in the coordinates of the paper, and the 20 versus 5 example -/

namespace RayRuns
set_option autoImplicit false
set_option maxHeartbeats 6900000
set_option maxRecDepth 38000

variable {u v g H k m x y p : ℕ}

def label (x y i : ℕ) := Nat.gcd (st x y i).1 (st x y i).2

/-- The initial pair is decreasing. Every pair from index 1 through k+1 is
increasing. The intervening k labels are units, and H divides the next one. -/
def Block (g H k x y : ℕ) : Prop :=
  Odd x ∧ Odd y ∧ y < x ∧ Nat.gcd x y = g ∧
  (∀ i ≤ k, (st x y (i+1)).1 < (st x y (i+1)).2) ∧
  (∀ i < k, label x y (i+1) = 1) ∧ H ∣ label x y (k+1)

/-- The offset is prescribed, including when the scale changes. -/
def OnRay (u v g H k m : ℕ) : Prop :=
  0 < m ∧ 0 < v ∧ v < u ∧ u.Coprime v ∧
  Block g H k (2*(m*u)-1) (2*(m*v)-1)

theorem block_iff (hp : 1 < H) :
    Block g H k x y ↔ hasRun (width x y) (depth x y) g H k x y := by
  constructor
  · rintro ⟨ox,oy,l,gcd,rise,_,dvd⟩
    exact ⟨ox,oy,l,rfl,rfl,gcd,fun i hi ↦ not_le_of_gt (rise i hi),dvd⟩
  intro t
  have units := (run_is_next hp t).2.2
  obtain ⟨ox,oy,l,_,_,gcd,rise,dvd⟩ := t
  exact ⟨ox,oy,l,gcd,fun i hi ↦ lt_of_not_ge (rise i hi),units,dvd⟩

theorem on_ray_iff (hp : 1 < H) :
    OnRay u v g H k m ↔ ∃ x y, hasRun u v g H k x y ∧ size x y = m := by
  constructor
  · rintro ⟨mp,vp,lt,cp,h⟩
    obtain ⟨_,_,_,sz,a,b⟩ := raise_start mp vp lt cp
    have t := (block_iff hp).mp h
    rw [a,b] at t
    exact ⟨_,_,t,sz⟩
  rintro ⟨x,y,t,rfl⟩
  obtain ⟨ox,oy,l,rfl,rfl,tail⟩ := t
  refine ⟨size_pos ox y,depth_pos x oy,width_depth ox oy l,width_norm ox y,?_⟩
  rw [←width_mul,←depth_mul,original ox,original oy]
  exact (block_iff hp).mpr ⟨ox,oy,l,rfl,rfl,tail⟩

theorem membership (hp : 1 < H) :
    k ∈ exactLengths u v g H ↔ ∃ m, OnRay u v g H k m := by
  rw [lengths_iff hp]
  constructor
  · rintro ⟨x,y,t⟩
    exact ⟨_,(on_ray_iff hp).mpr ⟨x,y,t,rfl⟩⟩
  rintro ⟨m,h⟩
  obtain ⟨x,y,t,_⟩ := (on_ray_iff hp).mp h
  exact ⟨x,y,t⟩

theorem five_lengths (hp : 1 < H) (u v g : ℕ) :
    ∃ L : Finset ℕ, (∀ k, k ∈ L ↔ ∃ m, OnRay u v g H k m) ∧
      L.card ≤ 5 ∧ L.card ≤ allowance H ∧
      (∀ p : ℕ, p.Prime → p ∣ H → (p%20=11 ∨ p%20=19) →
        L.card ≤ 3 ∧ ∀ k ∈ L, k < p-1) ∧
      ∀ k m, OnRay u v g H k m → m % (g*H) = scaleClass u v g H k := by
  refine ⟨exactLengths u v g H,fun _ ↦ membership hp,?_,list_bound hp u v g,?_,?_⟩
  · exact common_terminal hp (fun _ z ↦ (lengths_iff hp).mp z)
  · intro p pr d res
    exact mod_twenty_bound pr res hp d u v g
  intro k m h
  obtain ⟨x,y,t,rfl⟩ := (on_ray_iff hp).mp h
  exact run_class t

theorem even_empty (hp : 1 < H) (ev : Even H) (u v g : ℕ) :
    exactLengths u v g H = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨x,y,ox,oy,_,_,_,_,_,d⟩ := (lengths_iff hp).mp hi
  have h : Odd H := (odd_states ox oy (i+1)).1.of_dvd_nat (d.trans (Nat.gcd_dvd_left ..))
  exact Nat.not_odd_iff_even.mpr ev h

theorem lengths5 : exactLengths 15 1 7 5 = {2,6,10,14,18} := by
  have hp : 1 < 5 := by decide
  obtain ⟨h2,h6,h10,h14,h18⟩ := samples5
  have sub : ({2,6,10,14,18} : Finset ℕ) ⊆ exactLengths 15 1 7 5 := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact concrete_mem h2 hp
    · exact concrete_mem h6 hp
    · exact concrete_mem h10 hp
    · exact concrete_mem h14 hp
    · exact concrete_mem h18 hp
  exact (Finset.eq_of_subset_of_card_le sub ((list_bound hp 15 1 7).trans (by decide))).symm

theorem lengths3 : exactLengths 4 1 3 3 = {0,2,7} := by
  have hp : 1 < 3 := by decide
  obtain ⟨h0,h2,h7⟩ := samples3
  have sub : ({0,2,7} : Finset ℕ) ⊆ exactLengths 4 1 3 3 := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact concrete_mem h0 hp
    · exact concrete_mem h2 hp
    · exact concrete_mem h7 hp
  exact (Finset.eq_of_subset_of_card_le sub ((list_bound hp 4 1 3).trans (by decide))).symm

theorem lengths25 : exactLengths 29 1 7 25 = {5,6,8} := by
  have hp : 1 < 25 := by decide
  obtain ⟨h5,h6,h8⟩ := sharp25_samples
  have sub : ({5,6,8} : Finset ℕ) ⊆ exactLengths 29 1 7 25 := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact concrete_mem h5 hp
    · exact concrete_mem h6 hp
    · exact concrete_mem h8 hp
  exact (Finset.eq_of_subset_of_card_le sub ((list_bound hp 29 1 7).trans (by decide))).symm

theorem lengths7 : exactLengths 8 1 7 7 = {0,2,11,15} := by
  have hp : 1 < 7 := by decide
  obtain ⟨h0,h2,h11,h15⟩ := samples7
  have sub : ({0,2,11,15} : Finset ℕ) ⊆ exactLengths 8 1 7 7 := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact concrete_mem h0 hp
    · exact concrete_mem h2 hp
    · exact concrete_mem h11 hp
    · exact concrete_mem h15 hp
  exact (Finset.eq_of_subset_of_card_le sub ((list_bound hp 8 1 7).trans (by decide))).symm

def ExactFive (k m : ℕ) : Prop :=
  OnRay 15 1 7 5 k m ∧ label (2*(m*15)-1) (2*(m*1)-1) (k+1)=5

theorem literal_five {k m : ℕ} (hm : 0 < m) (t : sampleAt 5 15 1 7 k m) :
    ExactFive k m := by
  obtain ⟨ox,oy,l,_,_,gcd,rise,last⟩ := t
  refine ⟨⟨hm,by decide,by decide,by decide,(block_iff (by decide)).mpr ?_⟩,last⟩
  exact ⟨Nat.odd_iff.mpr ox,Nat.odd_iff.mpr oy,l,rfl,rfl,gcd,
    fun i hi ↦ rise ⟨i,by omega⟩,dvd_of_eq last.symm⟩

theorem five_exact : (∃ m, ExactFive k m) ↔ k ∈ ({2,6,10,14,18} : Finset ℕ) := by
  constructor
  · rintro ⟨m,h,_⟩
    rw [←lengths5]
    exact (membership (by decide)).mpr ⟨m,h⟩
  intro hi
  obtain ⟨a,b,c,d,e⟩ := samples5
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact ⟨18,literal_five (by decide) a⟩
  · exact ⟨60,literal_five (by decide) b⟩
  · exact ⟨102,literal_five (by decide) c⟩
  · exact ⟨354,literal_five (by decide) d⟩
  · exact ⟨186,literal_five (by decide) e⟩

theorem five_scale_classes :
    ((exactLengths 15 1 7 5).image (scaleClass 15 1 7 5)).card = 5 := by
  obtain ⟨a,b,c,d,e⟩ := samples5
  have t := (five_lengths (by decide : 1 < 5) 15 1 7)
  obtain ⟨_,_,_,_,_,key⟩ := t
  rw [lengths5]
  simp only [Finset.image_insert,Finset.image_singleton,
    ← key 2 18 (literal_five (by decide) a).1,
    ← key 6 60 (literal_five (by decide) b).1,
    ← key 10 102 (literal_five (by decide) c).1,
    ← key 14 354 (literal_five (by decide) d).1,
    ← key 18 186 (literal_five (by decide) e).1]
  decide +kernel

/-! ## Exact endpoint labels, with the primitive direction allowed to vary -/

def seeds : ℕ → ℕ × ℕ
  | 0 => (231,35)
  | 1 => (287,49)
  | 2 => (329,35)
  | 3 => (833,133)
  | 4 => (651,91)
  | 5 => (567,91)
  | 6 => (749,119)
  | 7 => (1043,161)
  | 8 => (581,77)
  | 9 => (1337,203)
  | 10 => (1589,203)
  | 11 => (1673,119)
  | 12 => (2261,203)
  | 13 => (707,35)
  | 14 => (1799,287)
  | 15 => (623,77)
  | 16 => (791,119)
  | 17 => (917,77)
  | 18 => (1379,161)
  | _ => (623,35)

def testSeed (k : ℕ) : Prop :=
  let (x,y) := seeds k
  x%2=1 ∧ y%2=1 ∧ y<x ∧ Nat.gcd x y=7 ∧
  (∀ i : Fin (k+1), (st x y (i.val+1)).1 < (st x y (i.val+1)).2) ∧
  label x y (k+1)=5

instance testDec (k : ℕ) : Decidable (testSeed k) := by
  unfold testSeed
  dsimp only
  infer_instance

theorem twenty_tests : ∀ i : Fin 20, testSeed i.val := by
  decide +kernel

theorem twenty : (∃ x y, Block 7 5 k x y ∧ label x y (k+1)=5) ↔ k < 20 := by
  constructor
  · rintro ⟨x,y,h,_⟩
    exact prime_gap (by decide : Nat.Prime 5)
      (u:=width x y) (v:=depth x y) (g:=7) ⟨x,y,(block_iff (by decide)).mp h⟩
  intro lt
  have t : testSeed k := twenty_tests ⟨k,lt⟩
  unfold testSeed at t
  dsimp only at t
  obtain ⟨ox,oy,l,gcd,rise,last⟩ := t
  refine ⟨_,_,(block_iff (by decide)).mpr ?_,last⟩
  exact ⟨Nat.odd_iff.mpr ox,Nat.odd_iff.mpr oy,l,rfl,rfl,gcd,
    fun i hi ↦ not_le_of_gt (rise ⟨i,by omega⟩),dvd_of_eq last.symm⟩

end RayRuns
