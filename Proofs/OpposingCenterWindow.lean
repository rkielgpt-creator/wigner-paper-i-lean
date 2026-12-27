module
public import OpposingCenterMixture

@[expose] public section

/-!
Paper I supplement, center of Proposition 6.1. The exact rational
window H(v) = (1 + ‖v‖²)⁻⁵. Fubini and the Gamma representation prove
uniform quadratic oscillation decay for arbitrary linear phases.
-/
noncomputable section
namespace Flandrin.OpposingCenter
open MeasureTheory Real Set
open Flandrin.OpposingCutoff
open scoped RealInnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def window (v : V) : ℝ := ((1+‖v‖^2)^5)⁻¹

def integralDensity (r a : ℝ) (w v : V) : ℂ :=
  (window v : ℂ) * (window (r • v) : ℂ) * wave (a*‖v‖^2 + ⟪w,v⟫)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem integrate_rates (r a : ℝ) (w v : V) :
    (∫ p, mixture r a w p v ∂rays) = (24:ℂ)^2 * integralDensity r a w v := by
  have he : (fun p => mixture r a w p v) =
      (fun p => Complex.ofReal (laplace 4 (1+‖v‖^2) p.1 *
        laplace 4 (1+r^2*‖v‖^2) p.2) * wave (a*‖v‖^2 + ⟪w,v⟫)) := by
    funext p
    rw [mixture,gaussian_eq,← mul_assoc,← Complex.ofReal_mul,rate,split_weight]
  rw [he,integral_mul_const,integral_complex_ofReal]
  unfold rays
  rw [integral_prod_mul (laplace 4 (1+‖v‖^2)) (laplace 4 (1+r^2*‖v‖^2)),
    laplace_integral 4 (by positivity),laplace_integral 4 (by positivity)]
  unfold integralDensity window
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  norm_num [Nat.factorial,div_pow,Complex.ofReal_mul]
  ring

theorem density_integrable (hd : Module.finrank ℝ V = 4) (r a : ℝ) (w : V) :
    Integrable (integralDensity r a w) := by
  have h := (mixture_integrable hd r a w).integral_prod_right
  refine (h.const_mul ((24:ℂ)^2)⁻¹).congr (ae_of_all _ fun v => ?_)
  change ((24:ℂ)^2)⁻¹ * (∫ p, mixture r a w p v ∂rays) = _
  rw [integrate_rates,inv_mul_cancel_left₀ (by norm_num)]

theorem window_oscillation (hd : Module.finrank ℝ V = 4) (r a : ℝ) (w : V) :
    ‖∫ v, integralDensity r a w v‖ ≤ (13*π^2/6) / (1+|a|)^2 := by
  have he := mixture_estimate hd r a w
  rw [integral_integral_swap (mixture_integrable hd r a w)] at he
  simp only [integrate_rates,integral_const_mul,norm_mul,norm_pow] at he
  norm_num at he
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [he]

#print axioms integrate_rates
#print axioms density_integrable
#print axioms window_oscillation
end Flandrin.OpposingCenter
