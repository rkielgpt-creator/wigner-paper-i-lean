module
public import CoherentLocalization

@[expose] public section

/-! Actual averaged ridge comparison and the two coherent charges. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Wigner.Fock Wigner.Strip.Interior
open scoped ComplexConjugate

variable {h : ℝ} (hh : 0 < h) {j : ℝ × ℝ → ℝ} {M : ℝ}
  (hj : Measurable j) (hb : ∀ p, |j p| ≤ M)

theorem averageOp_adjoint_of_real {w : ℝ × ℝ → ℂ} (hw : Measurable w)
    {L : ℝ} (hL : ∀ p, ‖w p‖ ≤ L) (hr : ∀ p, conj (w p) = w p) :
    (averageOp hw hL hh).adjoint = averageOp hw hL hh := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (𝕜 := ℂ) (averageOp hw hL hh g) f,
    averageOp_inner, averageOp_inner, map_mul]
  have hc : conj ((2 * (π:ℂ))⁻¹) = (2 * (π:ℂ))⁻¹ := by simp [map_ofNat]
  rw [hc, ← integral_conj]
  apply congrArg (fun c : ℂ => (2 * (π:ℂ))⁻¹ * c)
  apply integral_congr_ae
  filter_upwards with t
  simp only [directionOp, ridgeOperator_inner, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with s
  simp only [map_mul, hr, starRingEnd_apply, star_star]
  ac_rfl

def ovalCorrection : WaveSpace →L[ℂ] WaveSpace :=
  averageOp (M := M) (Complex.continuous_ofReal.measurable.comp hj)
    (fun p => by simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hb p) hh

def ovalError : WaveSpace →L[ℂ] WaveSpace :=
  ovalCorrection hh hj hb - trimmedOp hh hj hb

theorem ovalError_isSelfAdjoint : IsSelfAdjoint (ovalError hh hj hb) := by
  change (ovalError hh hj hb).adjoint = _
  rw [ovalError, map_sub]
  congr 1
  · exact averageOp_adjoint_of_real hh _ _ (fun _ => Complex.conj_ofReal _)
  · exact averageOp_adjoint_of_real hh _ _ (fun _ => Complex.conj_ofReal _)

/-- Quantitative operator localization using the exact averaged unblurred
and blurred line operators. The coherent-column and operator-norm
estimates are required at the parameters in use. -/
theorem ovalCorrection_globalerror {S : Set ℂ} (hS : MeasurableSet S)
    (hfin : coherentMeasure h S < ⊤) {e δ : ℝ} (he : 0 ≤ e)
    (hδ : ‖ovalError hh hj hb‖ ≤ δ)
    (hcol : ∀ z ∈ S, ‖ovalError hh hj hb (coherentState hh z)‖ ≤ e) (f : WaveSpace) :
    (∫ z, (meanRidge j z).re * ‖coherentV hh f z‖^2 ∂coherentMeasure h) -
      δ * (∫ z in Sᶜ, ‖coherentV hh f z‖^2 ∂coherentMeasure h) -
      2 * (e * √((coherentMeasure h).real S)) * ‖f‖^2
      ≤ (inner ℂ f (ovalCorrection hh hj hb f)).re := by
  have H := coherent_localized_error hh hS hfin (ovalError_isSelfAdjoint hh hj hb) he hδ hcol f
  change _ ≤ (inner ℂ f (ovalCorrection hh hj hb f - trimmedOp hh hj hb f)).re at H
  rw [inner_sub_right, Complex.sub_re, trimmedOp_coherent_diagonal hj hb hh] at H
  linarith

#print axioms ovalCorrection_globalerror
end Wigner.Oval
