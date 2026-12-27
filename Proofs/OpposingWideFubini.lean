module
public import OpposingWideTest

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingGlobal Flandrin.OpposingCutoff.Small
open scoped Real ComplexConjugate

/-- An absolutely integrable majorant before cancellation justifies
moving the temporal integral through both spatial variables. The
pointwise estimate is used after the interchange, only off-shell. -/
theorem wide_hs {μ : Measure (ℝ × ℝ)} [SFinite μ] {a b D : ℝ} (ha : 0 < a) (hD : 0 ≤ D)
    (A : Four → Four → ℝ × ℝ → ℂ)
    (hm : Measurable (fun z : (ℝ × ℝ) × Four × Four => A z.2.2 z.2.1 z.1))
    {W : ℝ × ℝ → ℝ} (hw : Integrable W μ)
    (hW : ∀ᵐ p ∂μ, ∀ X Y, ‖A X Y p‖ ≤ W p * wideDecay X * wideDecay Y)
    (hc : ∀ X Y, ‖Y‖ ≤ a ∨ b ≤ ‖Y‖ →
      ‖∫ p, A X Y p ∂μ‖ ≤ D * wideDecay X * wideDecay Y)
    (f g : Space Four) :
    ‖∫ p, ∫ Y, ∫ X, wideTest a b f g (Y,X) * A X Y p ∂volume ∂volume ∂μ‖ ≤
      D * (wideDecayNorm^2 * ‖f‖ * ‖g‖) := by
  let F (p : ℝ × ℝ) (z : Four × Four) := wideTest a b f g z * A z.2 z.1 p
  let ν : Measure (Four × Four) := volume.prod volume
  have hi : Integrable (Function.uncurry F) (μ.prod ν) := by
    refine (hw.mul_prod (wide_major_integrable f g)).mono'
      (((wide_test_measurable a b f g).comp measurable_snd).mul hm).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hW] with z hz
    exact wide_test_bound a b f g (hz z.2.2 z.2.1)
  have he : (∫ p, ∫ Y, ∫ X, wideTest a b f g (Y,X) * A X Y p ∂volume ∂volume ∂μ) =
      ∫ z, ∫ p, F p z ∂μ ∂ν := by
    rw [← integral_integral_swap hi]
    apply integral_congr_ae
    filter_upwards [hi.prod_right_ae] with p hp
    exact (integral_prod (F p) hp).symm
  rw [he]
  refine (norm_integral_le_of_norm_le ((wide_major_integrable f g).const_mul D) ?_).trans ?_
  · filter_upwards with z
    unfold F
    rw [integral_const_mul]
    by_cases h : ‖z.1‖ ≤ a ∨ b ≤ ‖z.1‖
    · exact wide_test_bound a b f g (hc z.2 z.1 h)
    push Not at h
    rw [wide_test_inside ha f g h.1.le h.2.le,zero_mul,norm_zero]
    exact mul_nonneg hD (mul_nonneg (mul_nonneg (norm_nonneg _) (wideDecay_pos _).le)
      (mul_nonneg (norm_nonneg _) (wideDecay_pos _).le))
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (wide_major_mass f g) hD

#print axioms wide_hs
end Wigner.Opposing.Tube
