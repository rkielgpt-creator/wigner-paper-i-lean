module
public import OpposingTemporalKernel

@[expose] public section

/-! The ordinary L² triangle inequality for three genuine temporal
kernels. Input integrability follows from continuity on the compact
energy interval and the input's L² membership. This is a generic
connector, independent of any angular phase or spectral estimate. -/

noncomputable section
namespace Flandrin.OpposingTemporal

open MeasureTheory Set
open Flandrin.OpposingCutoff

attribute [local instance] Measure.Subtype.measureSpace

/-- Each continuous input row pairs integrably with the actual
energy L² input. No pointwise bound on the L² representative is
assumed. -/
theorem tube_temporal_kernel_input_integrable_dot {a b : ℝ}
    (K : ℝ → ℝ → ℂ) (u : energy a b) (t : ℝ)
    (hK : ContinuousOn (K t) (Icc a b)) :
    Integrable (fun w : Icc a b => K t w * u w) := by
  have : IsFiniteMeasureOnCompacts (volume : Measure (Icc a b)) :=
    IsFiniteMeasureOnCompacts.comap' (volume : Measure ℝ) continuous_subtypeVal
      (MeasurableEmbedding.subtypeVal measurableSet_Icc)
  have hC : Continuous (fun w : Icc a b => K t w) := hK.domRestrict
  have hM : MemLp (fun w : Icc a b => K t w) 2 :=
    hC.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu : MemLp (fun w : Icc a b => u w) 2 :=
    Lp.memLp (show Lp ℂ 2 (volume : Measure (Icc a b)) from u)
  exact hM.integrable_mul hu

/-- Pointwise actual three-row linearity, with all three Bochner
integrals justified by the compact input-row lemma. -/
theorem tube_temporal_applyKernel_three_add_dot {a b : ℝ}
    (K0 Kπ Kr : ℝ → ℝ → ℂ)
    (h0 : ∀ t, ContinuousOn (K0 t) (Icc a b))
    (hπ : ∀ t, ContinuousOn (Kπ t) (Icc a b))
    (hr : ∀ t, ContinuousOn (Kr t) (Icc a b)) (u : energy a b) :
    applyKernel (fun t w => K0 t w + Kπ t w + Kr t w) u =
      applyKernel K0 u + applyKernel Kπ u + applyKernel Kr u := by
  funext t
  have hi0 := tube_temporal_kernel_input_integrable_dot K0 u t (h0 t)
  have hiπ := tube_temporal_kernel_input_integrable_dot Kπ u t (hπ t)
  have hir := tube_temporal_kernel_input_integrable_dot Kr u t (hr t)
  change (∫ w : Icc a b, (K0 t w + Kπ t w + Kr t w) * u w) =
    (∫ w : Icc a b, K0 t w * u w) + (∫ w : Icc a b, Kπ t w * u w) +
      (∫ w : Icc a b, Kr t w * u w)
  simp_rw [add_mul]
  calc
    _ = (∫ w : Icc a b, K0 t w * u w + Kπ t w * u w) +
        (∫ w : Icc a b, Kr t w * u w) := by
      simpa only [Pi.add_apply] using (integral_add (hi0.add hiπ) hir)
    _ = _ := by
      have h01 : (∫ w : Icc a b, K0 t w * u w + Kπ t w * u w) =
          (∫ w : Icc a b, K0 t w * u w) + (∫ w : Icc a b, Kπ t w * u w) :=
        integral_add hi0 hiπ
      rw [h01]

/-- The manuscript's ltwo is the L² norm of a square-integrable
representative. The standard eLpNorm integral formula gives this
equality directly. -/
theorem tube_temporal_ltwo_toLp_dot {f : ℝ → ℂ} (hf : MemLp f 2) :
    ltwo f = ‖hf.toLp f‖ := by
  unfold ltwo
  symm
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity)]
  norm_num [Real.sqrt_eq_rpow, Real.rpow_two, one_div]

/-- The three-term L² triangle inequality for actual measurable
representatives and any given individual bounds. -/
theorem tube_temporal_ltwo_three_add_dot {f0 fπ fr : ℝ → ℂ}
    (h0 : MemLp f0 2) (hπ : MemLp fπ 2) (hr : MemLp fr 2)
    {M0 Mπ Mr : ℝ}
    (hB0 : ltwo f0 ≤ M0) (hBπ : ltwo fπ ≤ Mπ) (hBr : ltwo fr ≤ Mr) :
    MemLp (f0 + fπ + fr) 2 ∧ ltwo (f0 + fπ + fr) ≤ M0 + Mπ + Mr := by
  let hSum : MemLp (f0 + fπ + fr) 2 := (h0.add hπ).add hr
  refine ⟨hSum, ?_⟩
  rw [tube_temporal_ltwo_toLp_dot hSum, MemLp.toLp_add (h0.add hπ) hr,
    MemLp.toLp_add h0 hπ]
  calc
    _ ≤ ‖h0.toLp f0 + hπ.toLp fπ‖ + ‖hr.toLp fr‖ := norm_add_le _ _
    _ ≤ (‖h0.toLp f0‖ + ‖hπ.toLp fπ‖) + ‖hr.toLp fr‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ = ltwo f0 + ltwo fπ + ltwo fr := by
      rw [tube_temporal_ltwo_toLp_dot h0, tube_temporal_ltwo_toLp_dot hπ,
        tube_temporal_ltwo_toLp_dot hr]
    _ ≤ M0 + Mπ + Mr := add_le_add (add_le_add hB0 hBπ) hBr

/-- Generic full three-kernel bound: continuity is only needed in
the input interval, and the given output estimates remain exact.
The result uses no assumption about the origin of these kernels. -/
theorem tube_temporal_applyKernel_three_add_bound_dot {a b : ℝ}
    (K0 Kπ Kr : ℝ → ℝ → ℂ)
    (h0 : ∀ t, ContinuousOn (K0 t) (Icc a b))
    (hπ : ∀ t, ContinuousOn (Kπ t) (Icc a b))
    (hr : ∀ t, ContinuousOn (Kr t) (Icc a b))
    (u : energy a b) {M0 Mπ Mr : ℝ}
    (hM0 : MemLp (applyKernel K0 u) 2)
    (hMπ : MemLp (applyKernel Kπ u) 2)
    (hMr : MemLp (applyKernel Kr u) 2)
    (hB0 : ltwo (applyKernel K0 u) ≤ M0)
    (hBπ : ltwo (applyKernel Kπ u) ≤ Mπ)
    (hBr : ltwo (applyKernel Kr u) ≤ Mr) :
    let F := applyKernel (fun t w => K0 t w + Kπ t w + Kr t w) u
    MemLp F 2 ∧ ltwo F ≤ M0 + Mπ + Mr := by
  dsimp only
  rw [tube_temporal_applyKernel_three_add_dot K0 Kπ Kr h0 hπ hr u]
  exact tube_temporal_ltwo_three_add_dot hM0 hMπ hMr hB0 hBπ hBr

#print axioms tube_temporal_kernel_input_integrable_dot
#print axioms tube_temporal_applyKernel_three_add_dot
#print axioms tube_temporal_ltwo_toLp_dot
#print axioms tube_temporal_ltwo_three_add_dot
#print axioms tube_temporal_applyKernel_three_add_bound_dot
end Flandrin.OpposingTemporal
