import Mathlib

/-! # The odd recurrence and the shifted primitive coordinates -/

namespace RayRuns
set_option autoImplicit false
set_option maxHeartbeats 6900000
set_option maxRecDepth 38000

variable {x y a b u v p n i t X Y U V q k d g m r s B A Z W M G L K C D h f j α β w H : ℕ}

/- The definition st is adapted from Sudharsan Rajendiran, open-math-agents,
   statements/oeis-a351871.lean (Apache-2.0). Namespace changed, conjecture omitted. -/

def st (x y : ℕ) : ℕ → ℕ × ℕ
  | 0 => (x, y)
  | k + 1 =>
    ((st x y k).2,
      Nat.gcd (st x y k).1 (st x y k).2 + ((st x y k).1 + (st x y k).2) / Nat.gcd (st x y k).1 (st x y k).2)

theorem odd_step {x y : ℕ} (hx : Odd x) (hy : Odd y) :
    Odd (x.gcd y + (x + y) / x.gcd y) := by
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_left x y
  have hg := Nat.Odd.of_mul_left (show Odd (x.gcd y * k) from hk ▸ hx)
  have hq : Even ((x + y) / x.gcd y) := by
    apply Nat.not_odd_iff_even.mp
    intro ho
    have product := Nat.odd_mul.mpr ⟨ho, hg⟩
    rw [Nat.div_mul_cancel (Nat.dvd_add (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y))] at product
    exact (Nat.not_odd_iff_even.mpr (hx.add_odd hy)) product
  exact hg.add_even hq

theorem odd_states {x y : ℕ} (hx : Odd x) (hy : Odd y) (i : ℕ) :
    Odd (st x y i).1 ∧ Odd (st x y i).2 := by
  induction i with
  | zero => exact ⟨hx, hy⟩
  | succ i previous => exact ⟨previous.2, odd_step previous.1 previous.2⟩

theorem odd_unequal_nonunit_step_bound {x y : ℕ} (hx : Odd x) (hy : Odd y) (hne : x ≠ y)
    (hg : 3 ≤ x.gcd y) :
    3 * (x.gcd y + (x + y) / x.gcd y) ≤ x + y + 9 := by
  let d := x.gcd y
  change 3 ≤ d at hg
  change 3 * (d + (x + y) / d) ≤ x + y + 9
  obtain ⟨u, ux⟩ := Nat.gcd_dvd_left x y
  obtain ⟨v, vy⟩ := Nat.gcd_dvd_right x y
  change x = d * u at ux
  change y = d * v at vy
  have uOdd := Nat.Odd.of_mul_right (show Odd (d * u) from ux ▸ hx)
  have vOdd := Nat.Odd.of_mul_right (show Odd (d * v) from vy ▸ hy)
  have distinct : u ≠ v := by
    intro eq
    exact hne (ux.trans ((congrArg (d * ·) eq).trans vy.symm))
  have normalized : 3 ≤ u + v := by
    obtain ⟨_, uParity⟩ := uOdd
    obtain ⟨_, vParity⟩ := vOdd
    omega
  have sum : x + y = d * (u + v) := by
    rw [Nat.mul_add, ← ux, ← vy]
  have dpos : 0 < d := by omega
  have divide : (x + y) / d = u + v := by
    rw [sum, Nat.mul_comm d, Nat.mul_div_cancel _ dpos]
  have dLower : (3 : ℤ) ≤ d := by exact_mod_cast hg
  have normLower : (3 : ℤ) ≤ (u : ℤ) + v := by exact_mod_cast normalized
  have productZ := mul_nonneg (sub_nonneg.mpr dLower) (sub_nonneg.mpr normLower)
  have comparison : (3 : ℤ) * ((d : ℤ) + ((u : ℤ) + v)) ≤ (d : ℤ) * ((u : ℤ) + v) + 9 := by
    nlinarith only [productZ]
  rw [divide, sum]
  exact_mod_cast comparison

def output (x y : ℕ) := x.gcd y + (x+y)/x.gcd y

/-! ## Half-shift and the initial gcd -/

def half (x : ℕ) := (x+1)/2

theorem odd_shift (h : Odd x) : 2*half x=x+1 := by
  obtain ⟨u,v⟩ := h
  unfold half
  omega

theorem shift_pos (h : Odd x) : 0 < half x := by
  have := odd_shift h
  omega

theorem original (h : Odd x) : 2*half x-1=x := by rw [odd_shift h];omega

theorem shift_pulls (h : 0 < X) : half (2*X-1)=X := by unfold half;omega

theorem shifted_odd (h : 0 < X) : Odd (2*X-1) := by
  exact ⟨X-1,by omega⟩

theorem shifted_sum (hx : Odd x) (hy : Odd y) :
    half (1+(x+y))=half x+half y := by
  have r := odd_shift hx
  have s := odd_shift hy
  unfold half at *
  omega

def fee (g : ℕ) := (g-1)*(g+2)/2

theorem fee_double (p : 0 < g) : 2*fee g+2=g^2+g := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g from p)
  unfold fee
  have e : (1+i-1)*(1+i+2)=(1+i)^2+(1+i)-2 := by
    rw [Nat.add_sub_cancel_left]
    apply Nat.eq_sub_of_add_eq
    ring
  have even : Even ((1+i-1)*(1+i+2)) := by
    rw [Nat.even_mul]
    simp only [Nat.even_iff]
    omega
  obtain ⟨j,h⟩ := even
  have := pow_pos (show 0 < 1+i by omega) 2
  omega

theorem fee_shift (ox : Odd x) (oy : Odd y) (pg : 0 < g)
    (e : g*output x y=x+y+g^2) :
    g*half (output x y)=half x+half y+fee g := by
  have o : Odd (output x y) := odd_step ox oy
  have tx := odd_shift ox
  have ty := odd_shift oy
  have tz := odd_shift o
  have f := fee_double pg
  nlinarith only [tx,ty,e,f,congrArg (g*·) tz]

theorem actual_eq (x y : ℕ) : x.gcd y*output x y=x+y+(x.gcd y)^2 := by
  rw [output,mul_add,Nat.mul_div_cancel' (Nat.dvd_add (Nat.gcd_dvd_left x y)
    (Nat.gcd_dvd_right x y)),sq,add_comm]

def firstDiv (x y : ℕ) := x.gcd y

theorem first_works (ox : Odd x) (oy : Odd y) :
    0 < firstDiv x y ∧
    firstDiv x y*half (output x y)=half x+half y+fee (firstDiv x y) := by
  unfold firstDiv
  have p := Nat.gcd_pos_of_pos_left y ox.pos
  exact ⟨p,fee_shift ox oy p (actual_eq ..)⟩

theorem divides_difference (l : Y ≤ X) (p : 0 < Y)
    (a : g ∣ 2*X-1) (b : g ∣ 2*Y-1) : g ∣ X-Y := by
  have v : g ∣ 2*(X-Y) := by
    rw [show 2*(X-Y)=(2*X-1)-(2*Y-1) by omega]
    exact Nat.dvd_sub a b
  have co : g.Coprime 2 := by
    apply Nat.coprime_two_right.mpr
    exact (shifted_odd p).of_dvd_nat b
  exact co.dvd_of_dvd_mul_left v

theorem first_coprime (h : 0 < X) (d1 : d ∣ X) (g1 : g ∣ 2*X-1) :
    g.Coprime d := by
  have h₁ := (Nat.gcd_dvd_left g d).trans g1
  have h₂ := (Nat.gcd_dvd_right g d).trans d1
  have three := dvd_mul_of_dvd_right h₂ 2
  have one := Nat.dvd_sub three h₁
  rw [show 2*X-(2*X-1)=1 by omega] at one
  exact Nat.eq_one_of_dvd_one one

theorem strict_scale (p : 0 < Y) (l : Y < X) (e : X=d*u) (f : Y=d*v)
    (a : g ∣ 2*X-1) (b : g ∣ 2*Y-1) :
    g ∣ u-v ∧ g ≤ u-v := by
  have ca := first_coprime (d:=d) (by omega : 0 < X) ⟨u,e⟩ a
  have x := divides_difference l.le p a b
  rw [e,f,←Nat.mul_sub] at x
  have y := ca.dvd_of_dvd_mul_left x
  have pd : 0 < d := Nat.pos_of_mul_pos_right (show 0 < d*v by omega)
  have lt : v < u := (mul_lt_mul_iff_right₀ pd).mp (by omega)
  exact ⟨y,Nat.le_of_dvd (by omega) y⟩

def size (x y : ℕ) := (half x).gcd (half y)

def width (x y : ℕ) := half x/size x y

def depth (x y : ℕ) := half y/size x y

theorem size_pos (ox : Odd x) (y : ℕ) : 0 < size x y :=
  Nat.gcd_pos_of_pos_left _ (shift_pos ox)

theorem width_mul (x y : ℕ) : half x=size x y*width x y :=
  (Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)).symm

theorem depth_mul (x y : ℕ) : half y=size x y*depth x y :=
  (Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)).symm

theorem width_pos (ox : Odd x) (y : ℕ) : 0 < width x y :=
  Nat.pos_of_mul_pos_left (show 0 < size x y*width x y by rw [←width_mul];exact shift_pos ox)

theorem depth_pos (x : ℕ) (oy : Odd y) : 0 < depth x y :=
  Nat.pos_of_mul_pos_left (show 0 < size x y*depth x y by rw [←depth_mul];exact shift_pos oy)

theorem width_norm (ox : Odd x) (y : ℕ) : (width x y).Coprime (depth x y) :=
  Nat.coprime_div_gcd_div_gcd (size_pos ox y)

theorem cop_initial (cp : u.Coprime v) (dv : g ∣ u-v) (l : v ≤ u) (odd : Odd g) :
    (g*v).Coprime (u+v) := by
  apply Nat.coprime_of_dvd
  intro p pr d a
  have vp : ¬p ∣ v := by
    intro w
    have e := Nat.dvd_gcd ((Nat.dvd_add_left w).mp a) w
    rw [cp.gcd_eq_one] at e
    exact pr.ne_one (Nat.eq_one_of_dvd_one e)
  have pd := (pr.dvd_mul.mp d).resolve_right vp
  have et : p ∣ 2*v := by
    rw [show 2*v=u+v-(u-v) by omega]
    exact Nat.dvd_sub a (pd.trans dv)
  have small := (pr.dvd_mul.mp et).resolve_right vp
  have pe := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp small
  rw [pe] at pd
  exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr pd)

theorem initial_divides (ox : Odd x) (oy : Odd y) (l : y < x) :
    firstDiv x y ∣ width x y-depth x y ∧ firstDiv x y ≤ width x y-depth x y := by
  have t := odd_shift ox
  have e := odd_shift oy
  rw [firstDiv]
  exact strict_scale (shift_pos oy) (by omega : half y < half x)
    (width_mul x y) (depth_mul x y)
    (by rw [original ox];exact Nat.gcd_dvd_left ..) (by rw [original oy];exact Nat.gcd_dvd_right ..)

theorem half_lt (ox : Odd x) (oy : Odd y) (lt : x < y) : half x < half y := by
  have := odd_shift ox
  have := odd_shift oy
  omega

theorem width_depth (ox : Odd x) (oy : Odd y) (l : y < x) :
    depth x y < width x y := by
  apply (mul_lt_mul_iff_right₀ (size_pos ox y)).mp
  rw [←width_mul,←depth_mul]
  exact half_lt oy ox l

theorem raise_start (mp : 0 < m) (vp : 0 < v) (lt : v < u) (cp : u.Coprime v) :
    let a := 2*(m*u)-1
    let b := 2*(m*v)-1
    Odd a ∧ Odd b ∧ b < a ∧ size a b=m ∧ width a b=u ∧ depth a b=v := by
  have pb := Nat.mul_pos mp vp
  have pa := Nat.mul_pos mp (vp.trans lt)
  have := Nat.mul_lt_mul_of_pos_left lt mp
  dsimp only
  have e : size (2*(m*u)-1) (2*(m*v)-1)=m := by
    rw [size,shift_pulls pa,shift_pulls pb,Nat.gcd_mul_left,cp.gcd_eq_one,mul_one]
  refine ⟨shifted_odd pa,shifted_odd pb,by omega,e,?_,?_⟩
  · rw [width,e,shift_pulls pa,Nat.mul_div_cancel_left _ mp]
  rw [depth,e,shift_pulls pb,Nat.mul_div_cancel_left _ mp]

/-! ## Increasing pairs and affine transport -/

def descent (x y i : ℕ) := (st x y i).2 ≤ (st x y i).1

theorem up_iff (ox : Odd x) (oy : Odd y) (l : x < y) :
    y < output x y ↔ x.gcd y=1 := by
  constructor
  · intro h
    by_contra v
    have r := Nat.odd_iff.mp (ox.of_dvd_nat (Nat.gcd_dvd_left x y))
    have low : 3 ≤ x.gcd y := by omega
    obtain ⟨j,e⟩ := Nat.gcd_dvd_right x y
    have u := Nat.gcd_le_left y ox.pos
    have high : 2 ≤ j := by
      by_contra! h
      have := Nat.mul_le_mul_left (x.gcd y) (show j ≤ 1 by omega)
      omega
    have y6 := Nat.mul_le_mul low high
    have := Nat.odd_iff.mp oy
    have := Nat.odd_iff.mp ox
    have z := odd_unequal_nonunit_step_bound ox oy l.ne low
    unfold output at h
    omega
  intro u
  rw [output,u,Nat.div_one]
  omega

theorem from_rise (ox : Odd x) (oy : Odd y) (l : x < y) (up : y < output x y) :
    half (output x y)=half x+half y := by
  rw [output,(up_iff ox oy l).mp up,Nat.div_one,shifted_sum ox oy]

instance descendTest (a b t : ℕ) : Decidable (descent a b t) := by
  unfold descent;infer_instance

def lin (u v g : ℕ) : ℕ → ℕ × ℕ
  | 0 => (g*v,u+v)
  | n+1 =>
    let z := lin u v g n
    (z.2,z.1+z.2)

def off (g : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,fee g)
  | n+1 =>
    let z := off g n
    (z.2,z.1+z.2)

def ribbon (v g k : ℕ) := (-1:ℤ)^k*(v:ℤ)*fee g

structure MapAt (u v g m k A U : ℕ) : Prop where
  left : g*A=m*(lin u v g k).1+(off g k).1
  right : g*U=m*(lin u v g k).2+(off g k).2
  bill : ((lin u v g k).1:ℤ)*U-(lin u v g k).2*A=ribbon v g k
  scale : u+v ≤ (lin u v g k).2
  primitive : (lin u v g k).1.Coprime (lin u v g k).2
  pos : 0 < (lin u v g k).1

theorem base_map (pv : 0 < v) (pg : 0 < g) (f : (g*v).Coprime (u+v))
    (eq : g*Z=m*(u+v)+fee g) : MapAt u v g m 0 (m*v) Z := by
  refine ⟨?_,?_,?_,le_rfl,f,Nat.mul_pos pg pv⟩
  · simp only [lin,off,add_zero]
    ring
  · exact eq
  · simp only [lin,ribbon,pow_zero,one_mul]
    push_cast
    zify at eq
    linear_combination (v:ℤ)*eq

theorem MapAt.more (z : MapAt u v g m k A U) (pv : 0 < v) :
    MapAt u v g m (k+1) U (A+U) := by
  refine ⟨z.right,?_,?_,?_,?_,?_⟩
  · simp only [lin,off,mul_add,z.left,z.right]
    omega
  · simp only [lin,ribbon,pow_succ]
    push_cast
    have d := z.bill
    rw [ribbon] at d
    linear_combination -d
  · simp only [lin]
    have := z.scale
    omega
  · simp only [lin]
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_add_self_right,Nat.gcd_comm]
    exact z.primitive.gcd_eq_one
  simp only [lin]
  have := z.scale
  omega

theorem map_actual (ox : Odd x) (oy : Odd y) (l : y < x)
    (mid : ∀ i ≤ k, ¬descent x y (i+1)) :
    MapAt (width x y) (depth x y) (firstDiv x y) (size x y) k
      (half (st x y (k+1)).1) (half (st x y (k+1)).2) := by
  have v := depth_pos x oy
  induction k with
  | zero =>
    have p := first_works ox oy
    have cop := cop_initial (width_norm ox y) (initial_divides ox oy l).1
      (Nat.div_le_div_right (by unfold half;omega : half y ≤ half x))
      (by rw [firstDiv];exact ox.of_dvd_nat (Nat.gcd_dvd_left ..))
    have z := base_map (m:=size x y) (Z:=half (output x y)) v p.1 cop
      (by rw [mul_add,←width_mul,←depth_mul];exact p.2)
    rw [←depth_mul] at z
    exact z
  | succ k ih =>
    obtain ⟨s,t⟩ := odd_states ox oy (k+1)
    have z := from_rise s t (lt_of_not_ge (mid _ (by omega))) (lt_of_not_ge (mid _ le_rfl))
    have q := (ih (fun j l ↦ mid j (by omega))).more v
    rw [←z] at q
    exact q

end RayRuns
