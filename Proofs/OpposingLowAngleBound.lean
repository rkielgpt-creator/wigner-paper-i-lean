module
public import OpposingLowMean

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

open Flandrin.OpposingCutoff Flandrin.OpposingByParts
open scoped ComplexConjugate InnerProductSpace
attribute [local instance] Measure.Subtype.measureSpace
variable {a b c d C : ℝ} {F : ℝ → ℝ → ℝ → ℂ}
attribute [local instance] interval_volume

theorem jointly.mean_bound (h : jointly F) {S : Set ℝ} (hs : IsCompact S)
    (hz : ∀ U ∉ S, ∀ θ W, F θ U W = 0) (hC : 0 ≤ C)
    (hb : ∀ θ, Bound a b (F θ) C) : Bound a b (angularMean F) C := by
  have hi : Bound a b (angleIntegral F) ((2*Real.pi)*C) := by
    intro u
    rw [show applyKernel (angleIntegral F) u =
        fun U => ∫ θ : Circle, applyKernel (F θ) u U from funext (h.swap u),mul_assoc]
    apply circle_mean (h.apply u) hs _ (mul_nonneg hC (norm_nonneg _)) (fun θ => (hb θ u).2)
    intro U hU θ
    simp only [applyKernel,hz _ hU,zero_mul,integral_zero]
  have hn := hi.const (((2*Real.pi:ℝ):ℂ)⁻¹)
  rw [norm_inv,Complex.norm_of_nonneg (by positivity : 0 ≤ 2*Real.pi),
    inv_mul_cancel_left₀ (by positivity : 2*Real.pi ≠ 0)] at hn
  have he : angularMean F = fun U W => ((2*Real.pi:ℝ):ℂ)⁻¹ * angleIntegral F U W := by
    funext U W
    rw [angularMean,angleIntegral,circle_integral (fun θ => F θ U W)]
  rw [he]
  exact hn

end Flandrin.OpposingTemporal.Stationary.Low
