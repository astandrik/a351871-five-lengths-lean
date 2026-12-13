import RayTest

/-! Literal checks for the principal statements. All named theorems are audited below. -/
set_option autoImplicit false
open RayRuns

example (u v g H : ℕ) (hH : 1 < H) :
    ∃ L : Finset ℕ, (∀ k, k ∈ L ↔ ∃ m, 0 < m ∧ 0 < v ∧ v < u ∧ u.Coprime v ∧
        let x := 2*(m*u)-1
        let y := 2*(m*v)-1
        Odd x ∧ Odd y ∧ y < x ∧ Nat.gcd x y = g ∧
        (∀ i ≤ k, (st x y (i+1)).1 < (st x y (i+1)).2) ∧
        (∀ i < k, Nat.gcd (st x y (i+1)).1 (st x y (i+1)).2 = 1) ∧
        H ∣ Nat.gcd (st x y (k+1)).1 (st x y (k+1)).2) ∧
      L.card ≤ 5 ∧ L.card ≤ (if H=5 then 5 else if 3 ∣ H ∨ 25 ∣ H then 3 else 4) ∧
      (∀ p : ℕ, p.Prime → p ∣ H → (p%20=11 ∨ p%20=19) →
        L.card ≤ 3 ∧ ∀ k ∈ L, k < p-1) ∧
      ∀ k m, OnRay u v g H k m → m % (g*H) = scaleClass u v g H k :=
  five_lengths hH u v g

example (k : ℕ) : (∃ x y, Block 7 5 k x y ∧ label x y (k+1) = 5) ↔ k < 20 := twenty
example (k : ℕ) : (∃ m, OnRay 15 1 7 5 k m ∧ label (2*(m*15)-1) (2*(m*1)-1) (k+1)=5) ↔
    k ∈ ({2,6,10,14,18} : Finset ℕ) := five_exact
example : (exactLengths 15 1 7 5).card = 5 := by rw [lengths5]; decide
example : ((exactLengths 15 1 7 5).image (scaleClass 15 1 7 5)).card = 5 :=
  five_scale_classes

example (u v g H : ℕ) (h : 1 < H) (n : (exactLengths u v g H).card = 5) :
    H = 5 ∧ (g%5 = 2 ∨ g%5 = 4) ∧ (u+v)%5 = (3*g*v)%5 ∧
    exactLengths u v g H = {2,6,10,14,18} := line_rigidity h n

example (u v g H : ℕ) (h : 1 < H) (n : (exactLengths u v g H).card = 5) :
    H=5 ∧ 5 ∣ u ∧ (g%30=7 ∨ (g%30=17 ∧ 3 ∣ v)) ∧
    exactLengths u v g H = {2,6,10,14,18} := rigidity h n

example (p : ℕ) [Fact p.Prime] (a : ZMod p) (e : a^2+a=1) (np : p ≠ 5)
    (lt : 2 < p) (test : ¬4 ∣ orderOf a) (H : ℕ) (b : 1 < H) (d : p ∣ H) (u v g : ℕ) :
    (exactLengths u v g H).card ≤ 3 ∧ ∀ k ∈ exactLengths u v g H,
      k < Nat.lcm 2 (orderOf a) := order_bound e np lt test b d u v g

example (p : ℕ) [Fact p.Prime] (a : ZMod p) (e : a^2+a=1) (np : p ≠ 5)
    (lt : 2 < p) (r : ℕ) (po : a^(2*r)=1) (od : Odd r)
    (H : ℕ) (b : 1 < H) (d : p ∣ H) (u v g : ℕ) :
    (exactLengths u v g H).card ≤ 3 ∧ ∀ k ∈ exactLengths u v g H,
      k < 2*r := odd_power_bound e np lt po od b d u v g

example : exactLengths 190 3 17 5 = {2,6,10,14,18} := lengths_g17
example : exactLengths 96 1 19 5 = {6,10,14,18} := lengths_g19
example : exactLengths 119 3 29 29 = {0,2,13} := exact29
example : exactLengths 536 3 41 41 = {0,2,23,39} := four41

example : exactLengths 712 1 79 29 = {10,11,13} := coprime29

/- Check both directions with the arithmetic conditions written out. -/
example (u v g H : ℕ) (big : 1 < H) (slope : g*v ≤ u+v) :
    (exactLengths u v g H).card=5 ↔ H=5 ∧ 0 < v ∧ v < u ∧ u.Coprime v ∧
      g ∣ u-v ∧ 5 ∣ u ∧ (g%30=7 ∨ (g%30=17 ∧ 3 ∣ v)) := by
  rw [upward_iff slope big]
  constructor
  · rintro ⟨e,⟨a,b,c,d,f,h⟩⟩
    exact ⟨e,a,b,c,d,f,h⟩
  rintro ⟨e,a,b,c,d,f,h⟩
  exact ⟨e,⟨a,b,c,d,f,h⟩⟩

example (u v g : ℕ) :
    (∀ k ∈ ({2,6,10,14,18} : Finset ℕ), ∀ N : ℕ, ∃ m : ℕ, N < m ∧
       OnRay u v g 5 k m ∧ label (2*(m*u)-1) (2*(m*v)-1) (k+1)=5) ↔
    (0 < v ∧ v < u ∧ u.Coprime v ∧ g ∣ u-v ∧ 5 ∣ u ∧
       (g%30=7 ∨ (g%30=17 ∧ 3 ∣ v))) ∧ g*v ≤ u+v := by
  change (∀ k ∈ fiveSet, ∀ N : ℕ, ∃ m, N < m ∧ ExactRun5 u v g k m) ↔ _
  rw [infinite_iff]
  constructor
  · rintro ⟨⟨a,b,c,d,f,h⟩,s⟩
    exact ⟨⟨a,b,c,d,f,h⟩,s⟩
  rintro ⟨⟨a,b,c,d,f,h⟩,s⟩
  exact ⟨⟨a,b,c,d,f,h⟩,s⟩

example (u v g : ℕ) (e : Eligible u v g) (s : g*v ≤ u+v) :
    ∀ k ∈ ({2,6,10,14,18} : Finset ℕ), ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      ∀ j, OnRay u v g 5 k (a+b*j) ∧
        label (2*((a+b*j)*u)-1) (2*((a+b*j)*v)-1) (k+1)=5 :=
  build_progressions e s

example (u v g H k : ℕ) (big : 1 < H) (down : u+v < g*v) :
    k ∈ exactLengths u v g H ↔
      ∃ m : Fin ((g-1)*(g+2)/2), trial false u v g H k m.val :=
  finite_membership big down

example (u v g H : ℕ) (big : 1 < H) :
    (exactLengths u v g H).card=5 ↔ H=5 ∧ Eligible u v g ∧
      (g*v ≤ u+v ∨ ∀ k ∈ fiveSet, search false u v g H k) := classification big

example (u v g : ℕ) :
    (∀ k ∈ fiveSet, ∃ m, OnRay u v g 5 k m ∧ label (2*(m*u)-1) (2*(m*v)-1) (k+1)=5)
      ↔ criterion true u v g 5 := exact_test

example : exactLengths 5975 166 37 5 = {2,6,10,14,18} := bounded_five
example : exactLengths 19295 536 37 5 = {2,10,14,18} := bounded_four
example : exactLengths 285695 7936 37 5 = {2,6,10,14,18} := bounded_multiple
example : ∀ k : ℕ, (∃ m, ExactRun5 285695 7936 37 k m) ↔
    k ∈ ({2,10,14,18} : Finset ℕ) := bounded_exact_four

/- Version 4. Minimality, the five lifts, strict slopes and the literal bounded test. -/
example : Function.minimalPeriod (pull 5) (1,1) = 20 := period_twenty
example (n : ℕ) : source 5 n = (1,1) ↔ 20 ∣ n := return_mod_five n

example (u v g : ℕ) (h : Eligible u v g) : g*v ≠ u+v := h.no_boundary
example (u v g : ℕ) :
    (∀ k ∈ ({2,6,10,14,18} : Finset ℕ), ∀ N : ℕ, ∃ m : ℕ, N < m ∧
       OnRay u v g 5 k m ∧ label (2*(m*u)-1) (2*(m*v)-1) (k+1)=5) ↔
    Eligible u v g ∧ g*v < u+v := infinite_strict_iff

example (j : Fin 5) :
    OnRay 65 2 7 5 2 (9+794535*j.val) ∧
      (ExactRun5 65 2 7 2 (9+794535*j.val) ↔ j.val ≠ 1) := lift_witnesses j
example (j : Fin 5) :
    let m := 9+794535*j.val
    let x := 2*(m*65)-1
    let y := 2*(m*2)-1
    label x y 0=7 ∧ label x y 1=1 ∧ label x y 2=1 ∧
      label x y 3=(if j.val=1 then 25 else 5) := (full_lifts j).2

example (u v g H k : ℕ) (b : Bool) (big : 1 < H) (down : u+v < g*v) :
    search b u v g H k ↔
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ ((g-1)*(g+2)-1)/(2*(g*v-(u+v))) ∧
        (2*m*v)%g = 1%g ∧
        OnRay u v g H k m ∧
        (b=true → Nat.gcd (st (2*(m*u)-1) (2*(m*v)-1) (k+1)).1
          (st (2*(m*u)-1) (2*(m*v)-1) (k+1)).2=H) := finite_literal b big down

example (u v g H : ℕ) (b : Bool) (big : 1 < H) :
    criterion b u v g H ↔
    ∃ S : Finset ℕ, S.card = 5 ∧
      ∀ k, k ∈ S ↔ ∃ m, OnRay u v g H k m ∧
          (b=true → label (2*(m*u)-1) (2*(m*v)-1) (k+1)=H) := criterion_cardinality b big
#print axioms RayRuns.odd_step
#print axioms RayRuns.odd_states
#print axioms RayRuns.odd_unequal_nonunit_step_bound
#print axioms RayRuns.odd_shift
#print axioms RayRuns.shift_pos
#print axioms RayRuns.original
#print axioms RayRuns.shift_pulls
#print axioms RayRuns.shifted_odd
#print axioms RayRuns.shifted_sum
#print axioms RayRuns.fee_double
#print axioms RayRuns.fee_shift
#print axioms RayRuns.actual_eq
#print axioms RayRuns.first_works
#print axioms RayRuns.divides_difference
#print axioms RayRuns.first_coprime
#print axioms RayRuns.strict_scale
#print axioms RayRuns.size_pos
#print axioms RayRuns.width_mul
#print axioms RayRuns.depth_mul
#print axioms RayRuns.width_pos
#print axioms RayRuns.depth_pos
#print axioms RayRuns.width_norm
#print axioms RayRuns.cop_initial
#print axioms RayRuns.initial_divides
#print axioms RayRuns.half_lt
#print axioms RayRuns.width_depth
#print axioms RayRuns.raise_start
#print axioms RayRuns.up_iff
#print axioms RayRuns.from_rise
#print axioms RayRuns.base_map
#print axioms RayRuns.MapAt.more
#print axioms RayRuns.map_actual
#print axioms RayRuns.along
#print axioms RayRuns.no_flat
#print axioms RayRuns.at_most_two
#print axioms RayRuns.at_end
#print axioms RayRuns.unit_step
#print axioms RayRuns.suffix_source
#print axioms RayRuns.source_separates
#print axioms RayRuns.back_form
#print axioms RayRuns.on_line
#print axioms RayRuns.separated
#print axioms RayRuns.only_line
#print axioms RayRuns.two_signs
#print axioms RayRuns.lengths_at_prime
#print axioms RayRuns.common_terminal
#print axioms RayRuns.checked
#print axioms RayRuns.samples3
#print axioms RayRuns.sharp3
#print axioms RayRuns.samples7
#print axioms RayRuns.sharp7
#print axioms RayRuns.samples5
#print axioms RayRuns.sharp5
#print axioms RayRuns.fan_count
#print axioms RayRuns.in_fan
#print axioms RayRuns.source_cover
#print axioms RayRuns.sources_unequal
#print axioms RayRuns.five_cycle
#print axioms RayRuns.period_twenty
#print axioms RayRuns.return_mod_five
#print axioms RayRuns.distinct_before_twenty
#print axioms RayRuns.prime_gap
#print axioms RayRuns.h_formula
#print axioms RayRuns.h_divides
#print axioms RayRuns.ray_next
#print axioms RayRuns.ray_add
#print axioms RayRuns.fault_ray
#print axioms RayRuns.row_dvd
#print axioms RayRuns.scale_law
#print axioms RayRuns.hit_fault
#print axioms RayRuns.in_class
#print axioms RayRuns.run_class
#print axioms RayRuns.run_is_next
#print axioms RayRuns.small_table
#print axioms RayRuns.sharp25_samples
#print axioms RayRuns.shift_row
#print axioms RayRuns.row_test
#print axioms RayRuns.line_bezout
#print axioms RayRuns.triple_det
#print axioms RayRuns.accept_smaller
#print axioms RayRuns.table_offsets
#print axioms RayRuns.power_five
#print axioms RayRuns.sharp25
#print axioms RayRuns.except_five
#print axioms RayRuns.refined_bound
#print axioms RayRuns.lengths_iff
#print axioms RayRuns.list_bound
#print axioms RayRuns.finite_cover
#print axioms RayRuns.norm_split
#print axioms RayRuns.root_distinct
#print axioms RayRuns.root_separation
#print axioms RayRuns.chord
#print axioms RayRuns.projection_source
#print axioms RayRuns.chord_power
#print axioms RayRuns.odd_power_card
#print axioms RayRuns.odd_power_bound
#print axioms RayRuns.order_iff_odd_power
#print axioms RayRuns.return_iff
#print axioms RayRuns.order_bound
#print axioms RayRuns.root_mod_twenty
#print axioms RayRuns.mod_twenty_bound
#print axioms RayRuns.concrete_mem
#print axioms RayRuns.samples11
#print axioms RayRuns.lengths11
#print axioms RayRuns.samples19
#print axioms RayRuns.lengths19
#print axioms RayRuns.block_iff
#print axioms RayRuns.on_ray_iff
#print axioms RayRuns.membership
#print axioms RayRuns.five_lengths
#print axioms RayRuns.even_empty
#print axioms RayRuns.lengths5
#print axioms RayRuns.lengths3
#print axioms RayRuns.lengths25
#print axioms RayRuns.lengths7
#print axioms RayRuns.literal_five
#print axioms RayRuns.five_exact
#print axioms RayRuns.five_scale_classes
#print axioms RayRuns.twenty_tests
#print axioms RayRuns.twenty
#print axioms RayRuns.line_table
#print axioms RayRuns.line_candidate
#print axioms RayRuns.line_rigidity
#print axioms RayRuns.two_forces_common_five
#print axioms RayRuns.residues_five
#print axioms RayRuns.early_three
#print axioms RayRuns.long_three
#print axioms RayRuns.rigidity
#print axioms RayRuns.witnesses17
#print axioms RayRuns.lengths_g17
#print axioms RayRuns.witnesses19
#print axioms RayRuns.lengths_g19
#print axioms RayRuns.card29
#print axioms RayRuns.exact29
#print axioms RayRuns.limit29
#print axioms RayRuns.coprime29_samples
#print axioms RayRuns.coprime29
#print axioms RayRuns.case41
#print axioms RayRuns.four41
#print axioms RayRuns.finite_order
#print axioms RayRuns.roots29
#print axioms RayRuns.roots41
#print axioms RayRuns.Eligible.odd
#print axioms RayRuns.Eligible.big
#print axioms RayRuns.Eligible.coprime
#print axioms RayRuns.Eligible.gv
#print axioms RayRuns.Eligible.v5
#print axioms RayRuns.Eligible.g5
#print axioms RayRuns.Eligible.nzd
#print axioms RayRuns.Eligible.no_boundary
#print axioms RayRuns.Eligible.strict_slope
#print axioms RayRuns.Eligible.fee_pos
#print axioms RayRuns.seed_exists
#print axioms RayRuns.Seed.relation
#print axioms RayRuns.Seed.positive
#print axioms RayRuns.Seed.qpos
#print axioms RayRuns.Seed.qv
#print axioms RayRuns.Seed.q5
#print axioms RayRuns.Seed.right_eq
#print axioms RayRuns.Seed.left_eq
#print axioms RayRuns.Seed.initial
#print axioms RayRuns.Seed.output_eq
#print axioms RayRuns.Seed.actual
#print axioms RayRuns.Seed.line
#print axioms RayRuns.Seed.shift
#print axioms RayRuns.level_count
#print axioms RayRuns.source_sign
#print axioms RayRuns.five_targets
#print axioms RayRuns.Seed.same_point
#print axioms RayRuns.Seed.safe_congr
#print axioms RayRuns.Seed.reaches
#print axioms RayRuns.Seed.prime_three
#print axioms RayRuns.Seed.prime_five
#print axioms RayRuns.Seed.large_prime
#print axioms RayRuns.reduce_back
#print axioms RayRuns.obstruction_mod
#print axioms RayRuns.obstruction_ne
#print axioms RayRuns.progression
#print axioms RayRuns.Seed.product_pos
#print axioms RayRuns.Seed.bad_prime
#print axioms RayRuns.Seed.prepare
#print axioms RayRuns.rise_iff
#print axioms RayRuns.unit_before
#print axioms RayRuns.at_target
#print axioms RayRuns.Seed.realize
#print axioms RayRuns.build_progressions
#print axioms RayRuns.five_of_witnesses
#print axioms RayRuns.necessary
#print axioms RayRuns.upward_iff
#print axioms RayRuns.scale_bound
#print axioms RayRuns.infinite_iff
#print axioms RayRuns.infinite_strict_iff
#print axioms RayRuns.trial_iff
#print axioms RayRuns.finite_test
#print axioms RayRuns.finite_membership
#print axioms RayRuns.test_correct
#print axioms RayRuns.classification
#print axioms RayRuns.exact_test
#print axioms RayRuns.cutoff
#print axioms RayRuns.finite_literal
#print axioms RayRuns.criterion_cardinality
#print axioms RayRuns.lift_data
#print axioms RayRuns.lift_residues
#print axioms RayRuns.full_lifts
#print axioms RayRuns.lift_witnesses
#print axioms RayRuns.margin
#print axioms RayRuns.bounded_five
#print axioms RayRuns.no_six
#print axioms RayRuns.bounded_four
#print axioms RayRuns.six_with_fifteen
#print axioms RayRuns.bounded_multiple
#print axioms RayRuns.six_not_exact
#print axioms RayRuns.exact_at_others
#print axioms RayRuns.bounded_exact_four
