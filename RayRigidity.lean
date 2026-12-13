import RayPaper

/-! # Rigidity at equality, including the two realizable residues of the first label modulo 30 -/

namespace RayRuns
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 38000

variable {u v g H k x y : ℕ}

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Necessary line condition only. G, V, B are g, v, u+v reduced modulo 5. -/
def candidates (G V B : ZMod 5) : Finset ℕ :=
  (Finset.range 20).filter fun i ↦
    cross5 (G*V,B) (source 5 i) = V*(G^2+G-2)

/-- A finite certificate on 125 triples. There is no bound on the integer seeds. -/

theorem line_table : ∀ G V B : ZMod 5, (G*V ≠ 0 ∨ B ≠ 0) →
    5 ≤ (candidates G V B).card →
    (G = 2 ∨ G = 4) ∧ B = 3*G*V ∧ candidates G V B = {2,6,10,14,18} := by
  decide +kernel

theorem line_candidate (h : accept 5 u v g k) :
    ((g:ZMod 5)*v ≠ 0 ∨ (↑(u+v:ℕ) : ZMod 5) ≠ 0) ∧
    k ∈ candidates g v (↑(u+v:ℕ) : ZMod 5) := by
  have pr : Nat.Prime 5 := by decide
  obtain ⟨nz,c⟩ := on_line pr h
  have pg : 0 < g := by
    obtain ⟨x,y,a,_,_,_,_,rfl,_⟩ := h
    exact Nat.gcd_pos_of_pos_left _ a.pos
  have f := congrArg (fun t : ℕ ↦ (t : ZMod 5)) (fee_double pg)
  simp only [lineDir,Nat.cast_mul] at nz c
  push_cast at f
  refine ⟨nz,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (prime_gap pr h),?_⟩⟩
  rw [c]
  push_cast
  linear_combination (v : ZMod 5)*f

theorem line_rigidity (big : 1 < H) (h : (exactLengths u v g H).card = 5) :
    H = 5 ∧ (g%5 = 2 ∨ g%5 = 4) ∧ (u+v)%5 = (3*g*v)%5 ∧
    exactLengths u v g H = {2,6,10,14,18} := by
  have eq : H = 5 := by
    by_contra ne
    have := except_five (u:=u) (v:=v) (g:=g) big ne (I:=exactLengths u v g H)
      (fun _ z ↦ (lengths_iff big).mp z)
    omega
  subst H
  have sub : exactLengths u v g 5 ⊆ candidates g v (↑(u+v:ℕ) : ZMod 5) :=
    fun _ z ↦ (line_candidate ((lengths_iff big).mp z)).2
  obtain ⟨i,z⟩ := Finset.card_pos.mp (h.symm ▸ (by decide : 0 < 5) :
    0 < (exactLengths u v g 5).card)
  have nz := (line_candidate ((lengths_iff big).mp z)).1
  obtain ⟨roots,dir,all⟩ := line_table _ _ _ nz (h.ge.trans (Finset.card_le_card sub))
  rw [all] at sub
  refine ⟨rfl,?_,?_,Finset.eq_of_subset_of_card_le sub (by rw [h];decide)⟩
  · rcases roots with a|a
    · left
      rw [←ZMod.val_natCast,a]
      decide
    right
    rw [←ZMod.val_natCast,a]
    decide
  rw [←ZMod.val_natCast,←ZMod.val_natCast,dir]
  push_cast
  rfl

/-! ## Length 2 excludes the second line candidate. A long block also constrains g modulo 3. -/

theorem two_forces_common_five (h : accept 5 u v g 2) (same : u % 5 = v % 5) : 5 ∣ g := by
  obtain ⟨x,y,ox,oy,_,hw,hd,hg,mid,dv⟩ := h
  have a := congrArg Prod.fst (suffix_source (i:=0) (n:=2) ox oy mid dv rfl)
  change (y : ZMod 5)+1 = (source 5 2).1 at a
  rw [show (source 5 2).1 = 1 by decide +kernel] at a
  have ey : 5 ∣ y := (ZMod.natCast_eq_zero_iff y 5).mp (add_right_cancel (a.trans (zero_add _).symm))
  have tx := odd_shift ox
  have ty := odd_shift oy
  rw [width_mul x y,hw] at tx
  rw [depth_mul x y,hd] at ty
  have eq : (x+1)%5 = (y+1)%5 := by
    rw [←tx,←ty,Nat.mul_mod 2 (size x y*u),Nat.mul_mod 2 (size x y*v),
      Nat.mul_mod (size x y) u, Nat.mul_mod (size x y) v,same]
  have ex : 5 ∣ x := by omega
  change Nat.gcd x y = g at hg
  rw [←hg]
  exact Nat.dvd_gcd ex ey

theorem residues_five (big : 1 < H) (h : (exactLengths u v g H).card = 5) :
    H=5 ∧ g%5=2 ∧ 5 ∣ u ∧ exactLengths u v g H = {2,6,10,14,18} := by
  obtain ⟨eq,roots,dir,all⟩ := line_rigidity big h
  subst H
  have key : 2 ∈ exactLengths u v g 5 := by rw [all]; decide
  have hit := (lengths_iff big).mp key
  rw [Nat.add_mod u v, Nat.mul_mod (3*g) v, Nat.mul_mod 3 g] at dir
  have r : g%5=2 := by
    rcases roots with a|a
    · exact a
    have := two_forces_common_five hit (by rw [a] at dir; norm_num at dir; omega)
    omega
  rw [r] at dir
  norm_num at dir
  exact ⟨rfl,r,by omega,all⟩

theorem early_three (ox : Odd x) (oy : Odd y)
    (mid : ∀ j ≤ k, ¬ descent x y (j+1)) (hk : 8 ≤ k) :
    atUnit 3 x y 0 = (0,0) := by
  have inv : Function.Injective (pull 3) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    obtain ⟨l,rfl⟩ := Prod.mk.inj e
    exact Prod.ext rfl (sub_left_inj.mp l)
  have covers : ∀ z : ZMod 3 × ZMod 3, z = (0,0) ∨ ∃ i : Fin 8, z = source 3 i.val := by
    decide +kernel
  rcases covers (atUnit 3 x y 0) with h|⟨i,hi⟩
  · exact h
  have back (j : ℕ) (hj : j ≤ k) :
      atUnit 3 x y 0 = (pull 3)^[j] (atUnit 3 x y j) := by
    induction j with
    | zero => rfl
    | succ r ih =>
      rw [ih (by omega), (unit_step (p:=3) ox oy mid (show r < k from hj)).2,
        Function.iterate_succ_apply]
  have z : atUnit 3 x y i.val = (1,1) :=
    (inv.iterate i.val) ((back i.val (by omega)).symm.trans hi)
  simp only [atUnit,Prod.mk.injEq,add_eq_right,ZMod.natCast_eq_zero_iff] at z
  have d := Nat.dvd_gcd z.1 z.2
  rw [(unit_step (p:=3) ox oy mid (show i.val < k by omega)).1] at d
  omega

theorem long_three (h : accept H u v g k) (hk : 8 ≤ k) :
    Odd g ∧ ¬3 ∣ g ∧ (g%3=2 → 3 ∣ v) := by
  obtain ⟨x,y,ox,oy,_,hw,hd,hg,mid,_⟩ := h
  change Nat.gcd x y = g at hg
  have div : g ∣ y := hg ▸ Nat.gcd_dvd_right x y
  have z := early_three ox oy mid hk
  have a : (y:ZMod 3)+1 = 0 := congrArg Prod.fst z
  have b : (output x y:ZMod 3)+1 = 0 := congrArg Prod.snd z
  have nd : ¬3 ∣ y := by
    intro hy
    rw [(ZMod.natCast_eq_zero_iff y 3).mpr hy,zero_add] at a
    exact one_ne_zero a
  refine ⟨oy.of_dvd_nat div,fun d ↦ nd (d.trans div),?_⟩
  intro g2
  by_contra hv
  have eq : (x+1)*v = (y+1)*u := by
    rw [←odd_shift ox,←odd_shift oy,width_mul x y,depth_mul x y,hw,hd]
    ring
  have eq' := congrArg (fun t : ℕ ↦ (t : ZMod 3)) eq
  push_cast at eq'
  rw [a,zero_mul] at eq'
  have cx := (mul_eq_zero.mp eq').resolve_right (mt (ZMod.natCast_eq_zero_iff v 3).mp hv)
  have gg : (g:ZMod 3) = 2 := by rw [←ZMod.natCast_mod g 3,g2]; norm_num
  have eq0 := actual_eq x y
  rw [hg] at eq0
  have eq1 := congrArg (fun t : ℕ ↦ (t : ZMod 3)) eq0
  push_cast at eq1
  rw [gg] at eq1
  have neg : ∀ a b c : ZMod 3, a+1=0 → b+1=0 → c+1=0 → 2*c = a+b+2^2 → False := by
    decide +kernel
  exact neg _ _ _ cx a b eq1

theorem rigidity (big : 1 < H) (h : (exactLengths u v g H).card = 5) :
    H=5 ∧ 5 ∣ u ∧ (g%30=7 ∨ (g%30=17 ∧ 3 ∣ v)) ∧
    exactLengths u v g H = {2,6,10,14,18} := by
  obtain ⟨eq,r,hu,L⟩ := residues_five big h
  have t : 18 ∈ exactLengths u v g H := by rw [L]; decide
  obtain ⟨og,ng,v3⟩ := long_three ((lengths_iff big).mp t) (by decide)
  rw [Nat.odd_iff] at og
  exact ⟨eq,hu,by omega,L⟩

/-! ## Both congruence classes occur, and the discarded one can give four lengths. -/

theorem witnesses17 :
    sampleAt 5 190 3 17 2 241 ∧
    sampleAt 5 190 3 17 6 190 ∧
    sampleAt 5 190 3 17 10 649 ∧
    sampleAt 5 190 3 17 14 853 ∧
    sampleAt 5 190 3 17 18 802 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem lengths_g17 : exactLengths 190 3 17 5 = {2,6,10,14,18} := by
  have big : 1 < 5 := by decide
  obtain ⟨h2,h6,h10,h14,h18⟩ := witnesses17
  have sub : ({2,6,10,14,18} : Finset ℕ) ⊆ exactLengths 190 3 17 5 := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact concrete_mem h2 big
    · exact concrete_mem h6 big
    · exact concrete_mem h10 big
    · exact concrete_mem h14 big
    · exact concrete_mem h18 big
  have upper : (exactLengths 190 3 17 5).card ≤ 5 := list_bound big 190 3 17
  exact (Finset.eq_of_subset_of_card_le sub (upper.trans (by decide))).symm

theorem witnesses19 :
    sampleAt 5 96 1 19 6 105 ∧
    sampleAt 5 96 1 19 10 162 ∧
    sampleAt 5 96 1 19 14 1074 ∧
    sampleAt 5 96 1 19 18 276 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem lengths_g19 : exactLengths 96 1 19 5 = {6,10,14,18} := by
  have big : 1 < 5 := by decide
  obtain ⟨h6,h10,h14,h18⟩ := witnesses19
  have sub : ({6,10,14,18} : Finset ℕ) ⊆ exactLengths 96 1 19 5 := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact concrete_mem h6 big
    · exact concrete_mem h10 big
    · exact concrete_mem h14 big
    · exact concrete_mem h18 big
  have upper : (exactLengths 96 1 19 5).card ≤ 5 := list_bound big 96 1 19
  have ne : (exactLengths 96 1 19 5).card ≠ 5 := by
    intro e
    have := (residues_five big e).2.1
    omega
  have upper4 : (exactLengths 96 1 19 5).card ≤ 4 := by omega
  exact (Finset.eq_of_subset_of_card_le sub (upper4.trans (by decide))).symm

/-! ## A split prime beyond the two classes, and a counterexample to removing the order test. -/

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

theorem card29 (u v g : ℕ) (big : 1 < H) (d : 29 ∣ H) :
    (exactLengths u v g H).card ≤ 3 :=
  odd_power_card (p:=29) (a:=5) (r:=7) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide) big d u v g

theorem exact29 : exactLengths 119 3 29 29 = {0,2,13} := by
  have hp : 1 < 29 := by decide
  have sub : ({0,2,13} : Finset ℕ) ⊆ exactLengths 119 3 29 29 := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact concrete_mem (m:=324) (by decide +kernel) hp
    · exact concrete_mem (m:=672) (by decide +kernel) hp
    · exact concrete_mem (m:=4181) (by decide +kernel) hp
  exact (Finset.eq_of_subset_of_card_le sub ((card29 119 3 29 hp (dvd_refl _)).trans (by decide))).symm

theorem limit29 (u v g : ℕ) (big : 1 < H) (d : 29 ∣ H) :
    (exactLengths u v g H).card ≤ 3 ∧ ∀ k ∈ exactLengths u v g H, k < 14 :=
  odd_power_bound (p:=29) (a:=5) (r:=7) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide) big d u v g

/-- No common prime between the two prescribed end labels, even at the last
    possible length. The sample predicate tests the exact last gcd. -/

theorem coprime29_samples :
    Nat.Coprime 79 29 ∧ sampleAt 29 712 1 79 10 17736 ∧
    sampleAt 29 712 1 79 11 2568 ∧ sampleAt 29 712 1 79 13 1146 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem coprime29 : exactLengths 712 1 79 29 = {10,11,13} := by
  have hp : 1 < 29 := by decide
  obtain ⟨_,a,b,c⟩ := coprime29_samples
  have sub : ({10,11,13} : Finset ℕ) ⊆ exactLengths 712 1 79 29 := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact concrete_mem a hp
    · exact concrete_mem b hp
    · exact concrete_mem c hp
  exact (Finset.eq_of_subset_of_card_le sub ((card29 712 1 79 hp (dvd_refl _)).trans (by decide))).symm

theorem case41 :
    sampleAt 41 536 3 41 0 499 ∧ sampleAt 41 536 3 41 2 2877 ∧
    sampleAt 41 536 3 41 23 5255 ∧ sampleAt 41 536 3 41 39 23336 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem four41 : exactLengths 536 3 41 41 = {0,2,23,39} := by
  have hp : 1 < 41 := by decide
  obtain ⟨a,b,c,d⟩ := case41
  have sub : ({0,2,23,39} : Finset ℕ) ⊆ exactLengths 536 3 41 41 := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact concrete_mem a hp
    · exact concrete_mem b hp
    · exact concrete_mem c hp
    · exact concrete_mem d hp
  exact (Finset.eq_of_subset_of_card_le sub ((list_bound hp 536 3 41).trans (by decide))).symm

/-- A positive exponent and the absence of earlier positive returns pin down the order. -/

theorem finite_order {p : ℕ} (a : ZMod p) (n : ℕ) (pos : 0 < n) (po : a^n=1)
    (low : ∀ i : Fin n, 0 < i.val → a^i.val ≠ 1) : orderOf a = n := by
  have dv := orderOf_dvd_iff_pow_eq_one.mpr po
  have le := Nat.le_of_dvd pos dv
  have nz : 0 < orderOf a := Nat.pos_of_dvd_of_pos dv pos
  exact le_antisymm le (le_of_not_gt fun lt ↦ low ⟨_,lt⟩ nz (pow_orderOf_eq_one a))

theorem roots29 :
    (5:ZMod 29)^2+5=1 ∧ orderOf (5:ZMod 29)=14 ∧
    (23:ZMod 29)^2+23=1 ∧ orderOf (23:ZMod 29)=7 := by
  exact ⟨by decide +kernel,finite_order _ _ (by decide) (by decide +kernel) (by decide +kernel),
    by decide +kernel,finite_order _ _ (by decide) (by decide +kernel) (by decide +kernel)⟩

theorem roots41 :
    (6:ZMod 41)^2+6=1 ∧ orderOf (6:ZMod 41)=40 ∧
    (34:ZMod 41)^2+34=1 ∧ orderOf (34:ZMod 41)=40 := by
  exact ⟨by decide +kernel,finite_order _ _ (by decide) (by decide +kernel) (by decide +kernel),
    by decide +kernel,finite_order _ _ (by decide) (by decide +kernel) (by decide +kernel)⟩

end RayRuns
