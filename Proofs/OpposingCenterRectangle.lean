module
public import OpposingCenterStrip

@[expose] public section
noncomputable section
namespace Flandrin.OpposingCenter.Pure
open MeasureTheory Set Real InverseCutoff OpposingGlobal Wigner.Opposing.Tube

theorem rectangle_bound {b σ L u v B : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L)
    (T : ℝ × ℝ → PhysOp 4) (hi : Integrable T)
    (hc : IntegrableOn (T ∘ chart b σ) (Icc u v ×ˢ Icc (-L) L))
    (hs : ∀ h ∈ Icc (-L) L, σ * ‖∫ τ in Icc u v, T (chart b σ (τ,h))‖ ≤ B) :
    ‖∫ p in strip b σ L u v, T p‖ ≤ 2*L*B := by
  have hs' : Integrable (Function.uncurry (fun τ h => T (chart b σ (τ,h))))
      ((volume.restrict (Icc u v)).prod (volume.restrict (Icc (-L) L))) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact hc
  rw [center_substitution hσ T hi,integral_smul,integral_integral_swap hs',← integral_smul]
  refine (norm_integral_le_of_norm_le (integrable_const B) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with h hh
    rw [norm_smul,Real.norm_of_nonneg hσ.le]
    exact hs h hh
  · rw [setIntegral_const,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul]
    ring

theorem masked_int {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → PhysOp 4}
    (hi : Integrable T μ) {m : X → ℂ} (hm : Measurable m) (hb : ∀ p, ‖m p‖ ≤ 1) :
    Integrable (fun p => m p • T p) μ := by
  refine hi.norm.mono' (hm.aestronglyMeasurable.smul hi.aestronglyMeasurable) ?_
  exact ae_of_all _ fun p => by
    rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hb p)

#print axioms rectangle_bound
#print axioms masked_int
end Flandrin.OpposingCenter.Pure
