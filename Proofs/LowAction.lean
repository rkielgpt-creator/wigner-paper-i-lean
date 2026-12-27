module
public import HermiteLadder
public import AngularGain

@[expose] public section

/-! A discrete action estimate for the low Hermite modes. -/
noncomputable section
namespace Wigner.Fock.Low
open Real Wigner.Strip Set

def price (x d : ℝ) := log (x+d) - log (x-d)
def value (x a d : ℝ) := x*d - a*price x d
def distRoot (x a : ℝ) := √(x^2-2*a)
def benefit (x a : ℝ) := value x a (distRoot x a)

private theorem desc {x a b c : ℝ} (hx : 0 < x) (hb : 0 ≤ b)
    (hbc : b < c) (hc : c < x) (he : b^2 = x^2 - 2*a) :
    value x a c ≤ value x a b := by
  let F := value x a
  let G := fun d => x - a*(1/(x+d) - (-1)/(x-d))
  have hd (t : ℝ) (ht : t ∈ Icc b c) : HasDerivAt F (G t) t := by
    have hp : 0 < x+t := by linarith [ht.1]
    have hn : 0 < x-t := by linarith [ht.2]
    unfold G F value price
    simpa only [mul_one] using! (((hasDerivAt_id' t).const_mul x).sub
      (((((hasDerivAt_id' t).const_add x).log hp.ne').sub
        (((hasDerivAt_id' t).const_sub x).log hn.ne')).const_mul a))
  have hcont : ContinuousOn F (Icc b c) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope F G hbc hcont
    (fun u hu => hd u (Ioo_subset_Icc_self hu))
  have hp : 0 < x+t := by linarith [ht.1]
  have hn : 0 < x-t := by linarith [ht.2]
  have hs : G t ≤ 0 := by
    unfold G
    field_simp
    nlinarith [mul_nonneg hx.le (show 0 ≤ t^2-b^2 by nlinarith [ht.1])]
  rw [h] at hs
  have hv := (div_le_iff₀ (sub_pos.mpr hbc)).mp hs
  change F c ≤ F b
  linarith

theorem root {x a : ℝ} (hx : 0 < x) (ha : 0 < a) (hh : 2*a ≤ x^2) :
    0 ≤ distRoot x a ∧ distRoot x a < x ∧ distRoot x a ^ 2 = x^2-2*a := by
  have hr : distRoot x a ^ 2 = x^2-2*a := Real.sq_sqrt (by linarith)
  exact ⟨sqrt_nonneg _, by nlinarith, hr⟩

theorem exp_price {x a : ℝ} (hx : 0 < x) (ha : 0 < a) (hh : 2*a ≤ x^2) :
    exp (price x (distRoot x a)) = 2*((x+distRoot x a)/2)^2 / a := by
  obtain ⟨hd, hd', he⟩ := root hx ha hh
  have hp : 0 < x+distRoot x a := by linarith
  have hn : 0 < x-distRoot x a := by linarith
  rw [price, exp_sub, exp_log hp, exp_log hn]
  have hu : (x+distRoot x a)*(x-distRoot x a) = 2*a := by nlinarith
  field_simp
  linarith [congrArg (fun v => (x+distRoot x a)*v) hu]

theorem benefit_step {x a h : ℝ} (hx : 0 < x) (ha : 0 < a) (hh : 0 < h)
    (hc : 2*(a+h) ≤ x^2) :
    benefit x a - h * price x (distRoot x a) ≤ benefit x (a+h) := by
  obtain ⟨hu,hv,he⟩ := root hx ha (show 2*a ≤ x^2 by linarith)
  obtain ⟨hr,_,hs⟩ := root hx (show 0 < a+h by positivity) hc
  have H := desc hx hr (show distRoot x (a+h) < distRoot x a by nlinarith) hv hs
  unfold benefit value at *
  linarith

theorem benefit_cost {x a V : ℝ} (hx : 0 < x) (ha : 0 < a)
    (hh : 2*a ≤ x^2) (hV : x^2 ≤ V) :
    benefit x a ≤ cost V a := by
  let d := distRoot x a
  let p := price x d / 2
  obtain ⟨hd,hd',_⟩ := root hx ha hh
  have hp : 0 < x+d := by unfold d; linarith
  have hn : 0 < x-d := by unfold d; linarith
  have hp0 : 0 ≤ p := by
    unfold p price
    apply div_nonneg _ (by norm_num)
    exact sub_nonneg.mpr (log_le_log hn (by unfold d; linarith))
  have hratio : exp (-2*p) = (x-d)/(x+d) := by
    rw [show -2*p = log (x-d) - log (x+d) by unfold p price; ring,
      exp_sub, exp_log hn, exp_log hp]
  have ht : tanh p = d / x := by
    rw [← slope_eq]
    change (1-exp (-2*p))/(1+exp (-2*p)) = _
    rw [hratio]
    field_simp
    ring
  have hv : 0 ≤ V := (sq_nonneg x).trans hV
  have hu : BddAbove ((fun y => V * tanh y - 2*a*y) '' Ici 0) := by
    refine ⟨V, ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact sub_le_self _ (mul_nonneg (by positivity) hy) |>.trans
      (mul_le_of_le_one_right hv (tanh_lt_one y).le)
  apply le_trans _ (le_csSup hu (mem_image_of_mem _ hp0))
  rw [ht]
  have h := mul_le_mul_of_nonneg_right hV (show 0 ≤ d/x from div_nonneg hd hx.le)
  rw [show x^2*(d/x) = x*d by field_simp] at h
  change x*d - a*price x d ≤ _
  unfold p
  linarith

def product (h x : ℝ) (n : ℕ) : ℝ :=
  (2/h)^n * (finiteProduct (realRoot.larger h x) n)^2 * exp (-x^2 / h)

private theorem base {h x : ℝ} (hx : 0 < x) (hh : 0 < h) (hc : 2*h ≤ x^2) :
    exp (-benefit x h / h) ≤ exp 2 * product h x 1 := by
  obtain ⟨hd,hu,he⟩ := root hx hh hc
  have hr : x^2 - 2*h ≤ x * distRoot x h := by nlinarith
  have hl : -benefit x h/h ≤ 2 + price x (distRoot x h) + -x^2/h := by
    unfold benefit value
    field_simp
    linarith
  apply le_trans (exp_le_exp.mpr hl)
  rw [exp_add, exp_add, exp_price hx hh hc]
  have hp : realRoot.larger h x 0 = x := by
    change (x + √(x*x - 2*(↑(0:ℕ):ℝ)*h))/2 = x
    rw [Nat.cast_zero, mul_zero, zero_mul, sub_zero, ← sq, Real.sqrt_sq hx.le]
    ring
  rw [product, finiteProduct_succ, finiteProduct_zero, hp, mul_one, pow_one, ← mul_assoc (exp 2)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le) (exp_pos _).le
  field_simp
  nlinarith

theorem telescope {h x : ℝ} {n : ℕ} (hx : 0 < x) (hh : 0 < h) (hn : 1 ≤ n)
    (hc : 2*(n:ℝ)*h ≤ x^2) :
    exp (-benefit x ((n:ℝ)*h)/h) * n.factorial ≤ exp 2 * n * product h x n := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Nat.cast_one, mul_one] at hc
    simpa using base hx hh hc
  | succ n hn ih =>
    rw [Nat.cast_succ] at hc
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hcut : 2*((n:ℝ)*h) ≤ x^2 := by linarith
    have hu := ih (by linarith)
    have ha : 0 < (n:ℝ)*h := by positivity
    have hb := benefit_step hx ha hh (by linarith)
    have hv : -benefit x (((n:ℝ)+1)*h)/h ≤
        -benefit x ((n:ℝ)*h)/h + price x (distRoot x ((n:ℝ)*h)) := by
      rw [add_mul, one_mul]
      rw [div_le_iff₀ hh, add_mul, div_mul_cancel₀ _ hh.ne']
      linarith
    have hd := exp_le_exp.mpr hv
    rw [exp_add, exp_price hx ha hcut] at hd
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hr : (x+distRoot x ((n:ℝ)*h))/2 = realRoot.larger h x n := by
      unfold distRoot
      rw [sq, ← mul_assoc]
      rfl
    rw [hr] at hd
    apply le_trans (mul_le_mul_of_nonneg_right hd (by positivity))
    let r := realRoot.larger h x n
    have he := mul_le_mul_of_nonneg_right hu (show 0 ≤ ((n:ℝ)+1) * (2*r^2/(n*h)) by positivity)
    convert he using 1
    · unfold r
      ring
    · unfold r product
      rw [finiteProduct_succ, pow_succ]
      field_simp

theorem vacuum_identity {h : ℝ} (hh : 0 < h) (x : ℝ) :
    √(π*h) * ‖hermite h 0 x‖^2 = exp (-x^2/h) := by
  rw [hermite_zero_eq, norm_mul, norm_inv, Complex.norm_of_nonneg (sqrt_nonneg _),
    Complex.norm_exp, Complex.ofReal_re, mul_pow, inv_pow, Real.sq_sqrt (by positivity),
    sq (exp _), ← exp_add, show -(x^2/(2*h)) + -(x^2/(2*h)) = -x^2/h by ring]
  field_simp

theorem product_wave {x h : ℝ} {n : ℕ} (hx : 0 < x) (hh : 0 < h)
    (hc : 2*(n:ℝ)*h ≤ x^2) :
    product h x n ≤ n.factorial * √(π*h) * ‖hermite h n x‖^2 := by
  have hu := hermite_monic_bound hh hx (by rw [← sq]; exact hc : 2*(n:ℝ)*h ≤ x*x)
  have hp := (realRoot.monic_product hx hh.le (by rw [← sq]; exact hc : 2*(n:ℝ)*h ≤ x*x)).1
  have hsq := pow_le_pow_left₀ (by positivity) hu 2
  rw [mul_pow, mul_pow, ← pow_mul, mul_comm n, pow_mul, Real.sq_sqrt (by positivity),
    mul_pow (√(n.factorial:ℝ)), Real.sq_sqrt (by positivity)] at hsq
  unfold product
  rw [← vacuum_identity hh]
  linarith only [mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg (π*h))]

open Filter Topology

theorem cost_zero {V : ℝ} (hv : 0 ≤ V) : V ≤ cost V 0 := by
  have hu : BddAbove ((fun y => V * tanh y - 2*0*y) '' Ici 0) := by
    refine ⟨V, ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    simpa using mul_le_of_le_one_right hv (tanh_lt_one y).le
  have he : Tendsto (fun y : ℝ => exp (-2*y)) atTop (𝓝 0) := by
    exact Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (show (-2:ℝ) < 0 by norm_num))
  have ht : Tendsto (fun y : ℝ => tanh y) atTop (𝓝 1) := by
    simp_rw [← slope_eq]
    change Tendsto (fun y => (1-exp (-2*y))/(1+exp (-2*y))) atTop (𝓝 1)
    simpa using! ((tendsto_const_nhds (x:=(1:ℝ))).sub he).div
      ((tendsto_const_nhds (x:=(1:ℝ))).add he) (by norm_num)
  have hv' : Tendsto (fun y : ℝ => V*tanh y - 2*0*y) atTop (𝓝 V) := by
    simpa using ht.const_mul V
  exact le_of_tendsto hv' (by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht'
    exact le_csSup hu (mem_image_of_mem _ ht'))

/-- Direct telescope from the physical Hermite product to the exact action. -/
theorem pointwise {x V h : ℝ} {n : ℕ} (hh : 0 < h) (hx : 0 < x)
    (hc : 2*(n:ℝ)*h ≤ x^2) (hV : x^2 ≤ V) :
    exp (-cost V ((n:ℝ)*h)/h) ≤ exp 2 * ((n:ℝ)+1) * √(π*h) * ‖hermite h n x‖^2 := by
  by_cases hn : n = 0
  · subst n
    rw [Nat.cast_zero, zero_mul, zero_add, mul_one, mul_assoc, vacuum_identity hh, ← exp_add]
    apply exp_le_exp.mpr
    have hb := cost_zero ((sq_nonneg x).trans hV)
    field_simp
    linarith
  have hp : 0 < (n:ℝ)*h := by positivity
  have hv := benefit_cost hx hp (by linarith : 2*((n:ℝ)*h) ≤ x^2) hV
  have ht := telescope hx hh (by omega : 1 ≤ n) hc
  have hw := product_wave hx hh hc
  apply le_trans (exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hv) hh.le))
  apply (mul_le_mul_iff_of_pos_right (show 0 < (n.factorial:ℝ) by positivity)).mp
  apply ht.trans
  apply le_trans (mul_le_mul_of_nonneg_left hw (by positivity : (0:ℝ) ≤ exp 2*n))
  linarith only [show 0 ≤ exp 2 * √(π*h) * ‖hermite h n x‖^2 * n.factorial by positivity]

#print axioms benefit_step
#print axioms telescope
#print axioms product_wave
#print axioms pointwise
end Wigner.Fock.Low

