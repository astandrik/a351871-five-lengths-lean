import RayCRT

/-! # From local conditions to actual gcd blocks -/

namespace RayRuns
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 38000

variable {u v g H k m n p i j t x y a b r q : ℕ}

/-- Require the exact terminal label five, as well as divisibility. -/
def ExactRun5 (u v g k m : ℕ) :=
  OnRay u v g 5 k m ∧ label (2*(m*u)-1) (2*(m*v)-1) (k+1)=5

/-- Each length may use its own arithmetic progression of positive scales. -/
def FiveProgressions (u v g : ℕ) :=
  ∀ k ∈ fiveSet, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ∀ j, ExactRun5 u v g k (a+b*j)

theorem rise_iff (mp : 0 < m) (vp : 0 < v) (lt : v < u) (cp : u.Coprime v)
    (first : Nat.gcd (2*(m*u)-1) (2*(m*v)-1) = g) :
    2*(m*v)-1 < output (2*(m*u)-1) (2*(m*v)-1) ↔
      m*(g*v) < m*(u+v)+fee g := by
  obtain ⟨ox,oy,_,_,_,_⟩ := raise_start mp vp lt cp
  have work := first_works ox oy
  rw [firstDiv,first] at work
  obtain ⟨pg,z⟩ := work
  have a := odd_shift (odd_step ox oy)
  change 2*half (output (2*(m*u)-1) (2*(m*v)-1)) =
    output (2*(m*u)-1) (2*(m*v)-1)+1 at a
  rw [shift_pulls (Nat.mul_pos mp (vp.trans lt)),shift_pulls (Nat.mul_pos mp vp),←mul_add] at z
  rw [←z,show m*(g*v)=g*(m*v) by ring,mul_lt_mul_iff_right₀ pg]
  have := Nat.mul_pos mp vp
  omega

theorem unit_before (ox : Odd x) (oy : Odd y)
    (start : y < output x y)
    (safe : ∀ i < k, ∀ p : ℕ, p.Prime → 2 < p → atUnit p x y 0 ≠ source p i) :
    ∀ i ≤ k, ¬descent x y (i+1) := by
  suffices ∀ n ≤ k, ∀ i ≤ n, ¬descent x y (i+1) from this k le_rfl
  intro n
  induction n with
  | zero =>
    intro _ i hi
    have := Nat.eq_zero_of_le_zero hi
    subst i
    exact not_le_of_gt start
  | succ n ih =>
    intro h i hi
    have mid := ih (by omega)
    by_cases sm : i ≤ n
    · exact mid i sm
    have eq : i = n+1 := by omega
    subst i
    obtain ⟨a,b⟩ := odd_states ox oy (n+1)
    have l := lt_of_not_ge (mid _ le_rfl)
    apply not_le_of_gt
    apply (up_iff a b l).mpr
    by_contra ne
    obtain ⟨p,pr,d⟩ := Nat.exists_prime_and_dvd ne
    have po : Odd p := a.of_dvd_nat (d.trans (Nat.gcd_dvd_left ..))
    have big := pr.two_le
    rw [Nat.odd_iff] at po
    exact safe n h p pr (by omega)
      (suffix_source (i:=0) ox oy mid d (show 0+n=n by omega))

theorem at_target (ox : Odd x) (oy : Odd y)
    (mid : ∀ i ≤ k, ¬descent x y (i+1)) (h : atUnit p x y 0=source p k) :
    p ∣ label x y (k+1) := by
  have inv : Function.Injective (pull p) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    obtain ⟨l,rfl⟩ := Prod.mk.inj e
    exact Prod.ext rfl (sub_left_inj.mp l)
  have steps (j : ℕ) (hj : j ≤ k) :
      atUnit p x y 0 = (pull p)^[j] (atUnit p x y j) := by
    induction j with
    | zero => rfl
    | succ r ih =>
      rw [ih (by omega),(unit_step (p:=p) ox oy mid (show r < k from hj)).2,
        Function.iterate_succ_apply]
  have z : atUnit p x y k=(1,1) := (inv.iterate k) ((steps k le_rfl).symm.trans h)
  simp only [atUnit,Prod.mk.injEq,add_eq_right,ZMod.natCast_eq_zero_iff] at z
  exact Nat.dvd_gcd z.1 z.2

namespace Seed
variable (s : Seed u v g)

theorem realize (slope : g*v ≤ u+v) (hk : k ∈ fiveSet) (ready : s.Ready k t) :
    ExactRun5 u v g k (s.scale t) := by
  have h := s.ok
  obtain ⟨ox,oy,l,_,_,_⟩ := raise_start (s.positive t) h.pos h.lt h.prim
  change Odd (s.leftTerm t) at ox
  change Odd (s.rightTerm t) at oy
  have co : (s.quotient t).Coprime s.q := by
    apply Nat.coprime_of_dvd
    intro p pr d w
    have po : Odd p := oy.of_dvd_nat (by rw [s.right_eq];exact dvd_mul_of_dvd_right d g)
    have big := pr.two_le
    rw [Nat.odd_iff] at po
    exact ready.starts p pr (by omega) w d
  have eq := s.initial co
  have start : s.rightTerm t < output (s.leftTerm t) (s.rightTerm t) := by
    apply (rise_iff (s.positive t) h.pos h.lt h.prim eq).mpr
    have := Nat.mul_le_mul_left (s.scale t) slope
    have := h.fee_pos
    omega
  have mid : ∀ i ≤ k, ¬descent (s.leftTerm t) (s.rightTerm t) (i+1) := by
    apply unit_before ox oy start
    intro i hi p pr hp
    rw [s.actual eq]
    by_cases z : p=5
    · subst p
      rw [ready.target]
      exact ((five_targets hk).2 i hi).symm
    exact ready.clean p pr hp z i hi.le
  have hit := at_target ox oy mid ((s.actual eq 5).trans ready.target)
  have last : label (s.leftTerm t) (s.rightTerm t) (k+1)=5 := by
    obtain ⟨r,e⟩ := hit
    suffices r=1 by rw [e,this,mul_one]
    by_contra ne
    obtain ⟨p,pr,d⟩ := Nat.exists_prime_and_dvd ne
    have d0 : p ∣ label (s.leftTerm t) (s.rightTerm t) (k+1) := by
      rw [e];exact dvd_mul_of_dvd_right d 5
    have po : Odd p := (odd_states ox oy (k+1)).1.of_dvd_nat (d0.trans (Nat.gcd_dvd_left ..))
    have big := pr.two_le
    rw [Nat.odd_iff] at po
    by_cases h5 : p=5
    · subst p
      have lift : 25 ∣ label (s.leftTerm t) (s.rightTerm t) (k+1) := by
        rw [e];exact Nat.mul_dvd_mul (dvd_refl 5) d
      exact ready.lift ((s.actual eq 25).symm.trans
        (suffix_source (i:=0) ox oy mid lift (show 0+k=k by omega)))
    exact ready.clean p pr (by omega) h5 k le_rfl ((s.actual eq p).symm.trans
      (suffix_source (i:=0) ox oy mid d0 (show 0+k=k by omega)))
  refine ⟨⟨s.positive t,h.pos,h.lt,h.prim,(block_iff (by decide : 1 < 5)).mpr ?_⟩,last⟩
  exact ⟨ox,oy,l,rfl,rfl,eq,mid,hit⟩

end Seed

theorem build_progressions (h : Eligible u v g) (slope : g*v ≤ u+v) :
    FiveProgressions u v g := by
  obtain ⟨s⟩ := seed_exists h
  intro k hk
  obtain ⟨a,b,pb,plan⟩ := s.prepare hk
  refine ⟨s.scale a,g*b,s.positive a,Nat.mul_pos h.odd.pos pb,?_⟩
  intro j
  rw [show s.scale a+g*b*j=s.scale (a+b*j) by unfold Seed.scale;ring]
  exact s.realize slope hk (plan j)

theorem five_of_witnesses (hit : ∀ k ∈ fiveSet, ∃ m, OnRay u v g 5 k m) :
    exactLengths u v g 5=fiveSet := by
  have sub : fiveSet ⊆ exactLengths u v g 5 :=
    fun _ e ↦ (membership (by decide)).mpr (hit _ e)
  exact (Finset.eq_of_subset_of_card_le sub
    ((list_bound (by decide : 1 < 5) u v g).trans (by decide +kernel))).symm

theorem necessary (big : 1 < H) (n : (exactLengths u v g H).card=5) :
    H=5 ∧ Eligible u v g ∧ exactLengths u v g H=fiveSet := by
  obtain ⟨eh,hu,cl,L⟩ := rigidity big n
  have mem : 2 ∈ exactLengths u v g H := by rw [L];decide
  obtain ⟨m,hit⟩ := (membership big).mp mem
  have pos := hit.2.1
  have lt := hit.2.2.1
  have cp := hit.2.2.2.1
  obtain ⟨x,y,⟨ox,oy,l,w,d,f,_⟩,_⟩ := (on_ray_iff big).mp hit
  have div := (initial_divides ox oy l).1
  rw [w,d,f] at div
  exact ⟨eh,⟨pos,lt,cp,div,hu,cl⟩,L⟩

theorem upward_iff (slope : g*v ≤ u+v) (big : 1 < H) :
    (exactLengths u v g H).card=5 ↔ H=5 ∧ Eligible u v g := by
  constructor
  · intro n
    exact ⟨(necessary big n).1,(necessary big n).2.1⟩
  rintro ⟨rfl,h⟩
  have f := build_progressions h slope
  have w : ∀ k ∈ fiveSet, ∃ m, OnRay u v g 5 k m := by
    intro k hk
    obtain ⟨a,_,_,_,e⟩ := f k hk
    exact ⟨_,(e 0).1⟩
  rw [five_of_witnesses w]
  decide +kernel

theorem scale_bound (hit : OnRay u v g H k m) :
    m*(g*v-(u+v)) < fee g ∨ g*v ≤ u+v := by
  obtain ⟨mp,vp,lt,cp,_,_,_,eq,rise,_⟩ := hit
  have z : 2*(m*v)-1 < output (2*(m*u)-1) (2*(m*v)-1) := rise 0 (Nat.zero_le k)
  have e := (rise_iff mp vp lt cp eq).mp z
  by_cases le : g*v ≤ u+v
  · exact Or.inr le
  left
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left m (le_of_not_ge le)
  omega

theorem infinite_iff :
    (∀ k ∈ fiveSet, ∀ N : ℕ, ∃ m, N < m ∧ ExactRun5 u v g k m) ↔
    Eligible u v g ∧ g*v ≤ u+v := by
  constructor
  · intro h
    have w : ∀ k ∈ fiveSet, ∃ m, OnRay u v g 5 k m := by
      intro k hk
      obtain ⟨m,_,e⟩ := h k hk 0
      exact ⟨m,e.1⟩
    have n : (exactLengths u v g 5).card=5 := by rw [five_of_witnesses w];decide +kernel
    refine ⟨(necessary (by decide) n).2.1,?_⟩
    obtain ⟨m,hi,e⟩ := h 2 (by decide +kernel) (fee g)
    rcases scale_bound e.1 with b|b
    · by_contra! a
      have q := Nat.le_mul_of_pos_right m (Nat.sub_pos_of_lt a)
      omega
    exact b
  rintro ⟨h,sl⟩ k hk N
  obtain ⟨a,b,pa,pb,f⟩ := build_progressions h sl k hk
  exact ⟨_,by have := Nat.le_mul_of_pos_left N pb;omega,f N⟩

/-- With the empty boundary removed, the criterion uses a strict inequality. -/
theorem infinite_strict_iff :
    (∀ k ∈ fiveSet, ∀ N : ℕ, ∃ m, N < m ∧ ExactRun5 u v g k m) ↔
    Eligible u v g ∧ g*v < u+v := by
  rw [infinite_iff]
  exact ⟨fun ⟨h,sl⟩ ↦ ⟨h,h.strict_slope.mp sl⟩,
    fun ⟨h,sl⟩ ↦ ⟨h,sl.le⟩⟩

end RayRuns
