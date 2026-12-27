module
public import OpposingCenterGamma

@[expose] public section

/-!
Paper I supplement §6.2. Absolute integrability and a uniform
oscillatory bound for the two-parameter Gaussian mixture producing
the rational-window Gram kernel.
-/
noncomputable section
namespace Flandrin.OpposingCenter
open MeasureTheory Real Set
open Flandrin.OpposingCutoff
open scoped RealInnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def rate (r : ℝ) (p : ℝ × ℝ) : ℝ := p.1 + r^2*p.2

def mixture (r a : ℝ) (w : V) (p : ℝ × ℝ) (v : V) : ℂ :=
  (weight p : ℂ) * gaussian (rate r p) a w v

theorem rate_pos (r : ℝ) {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) : 0 < rate r p :=
  add_pos_of_pos_of_nonneg hp.1 (mul_nonneg (sq_nonneg _) hp.2.le)

theorem rate_le (r : ℝ) {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) : p.1^2 ≤ (rate r p)^2 :=
  pow_le_pow_left₀ hp.1.le (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hp.2.le)) 2

theorem weighted_rate_le (r : ℝ) {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    weight p * (π^2 / (rate r p)^2) ≤ π^2 * small p := by
  rw [weight_eq,← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos (rate_pos r hp))]
  have h := mul_le_mul_of_nonneg_left (rate_le r hp)
    (mul_nonneg (sq_nonneg π) (small_nonneg hp))
  linarith only [h]

theorem weighted_osc_le (r a : ℝ) {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    (1+|a|)^2 * (weight p * (π^2 / ((rate r p)^2 + a^2))) ≤
      2*π^2 * (small p + weight p) := by
  have h₀ : 0 < (rate r p)^2 := sq_pos_of_pos (rate_pos r hp)
  have hv : (1+|a|)^2 ≤ 2*(1+a^2) := by
    nlinarith only [sq_nonneg (1-|a|),sq_abs a]
  have hs := small_nonneg hp
  have hw := weight_nonneg hp
  refine (mul_le_mul_of_nonneg_right hv (by positivity)).trans ?_
  have h₁ : weight p * (π^2 / ((rate r p)^2 + a^2)) ≤ π^2 * small p :=
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (sq_nonneg _) h₀ (le_add_of_nonneg_right (sq_nonneg _))) hw).trans
      (weighted_rate_le r hp)
  have h₂ : a^2 * (weight p * (π^2 / ((rate r p)^2 + a^2))) ≤ π^2 * weight p := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg π) hw) h₀.le]
  linarith only [h₁,h₂]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem mixture_continuous (r a : ℝ) (w : V) : Continuous (Function.uncurry (mixture r a w)) := by
  unfold Function.uncurry mixture weight laplace rate gaussian
  fun_prop

theorem mixture_integrable (hd : Module.finrank ℝ V = 4) (r a : ℝ) (w : V) :
    Integrable (Function.uncurry (mixture r a w)) (rays.prod volume) := by
  have hm := (mixture_continuous r a w).aestronglyMeasurable (μ:=rays.prod volume)
  apply (integrable_prod_iff hm).mpr
  constructor
  · filter_upwards [rays_pos] with p hp
    exact (gaussian_integrable (rate_pos r hp) a w).const_mul (weight p : ℂ)
  · refine (small_integrable.const_mul (π^2)).mono' hm.norm.integral_prod_right' ?_
    filter_upwards [rays_pos] with p hp
    change ‖∫ v, ‖(↑(weight p):ℂ) * gaussian (rate r p) a w v‖‖ ≤ π^2 * small p
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp only [norm_mul,Complex.norm_of_nonneg (weight_nonneg hp),integral_const_mul,
      gaussian_mass hd (rate_pos r hp)]
    exact weighted_rate_le r hp

theorem mixture_estimate (hd : Module.finrank ℝ V = 4) (r a : ℝ) (w : V) :
    (1+|a|)^2 * ‖∫ p, ∫ v, mixture r a w p v ∂volume ∂rays‖ ≤
      2*π^2 * (2*24+24^2) := by
  let I (p : ℝ × ℝ) := ∫ v, mixture r a w p v
  have h : (1+|a|)^2 * ‖∫ p, I p ∂rays‖ =
      ‖∫ p, Complex.ofReal ((1+|a|)^2) * I p ∂rays‖ := by
    rw [integral_const_mul,norm_mul,Complex.norm_of_nonneg (sq_nonneg _)]
  rw [h]
  have hi := (small_integrable.add weight_integrable).const_mul (2*π^2)
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  · filter_upwards [rays_pos] with p hp
    simp only [I,mixture,integral_const_mul,norm_mul,Complex.norm_of_nonneg (sq_nonneg _),
      Complex.norm_of_nonneg (weight_nonneg hp)]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (gaussian_bound hd (rate_pos r hp) a w) (weight_nonneg hp))
      (sq_nonneg _)).trans (weighted_osc_le r a hp)
  · simp only [Pi.add_apply,le_refl,integral_const_mul,integral_add small_integrable weight_integrable,small_mass,weight_mass]

#print axioms mixture_integrable
#print axioms mixture_estimate
end Flandrin.OpposingCenter
