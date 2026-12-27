module
public import WalkTransport
public import OvalAffineCovariance
public import WalkRescale

@[expose] public section

/-!
# From phase covariance to localization conjugacy at unit scale
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's setup.tex 30-42 and walk.tex 38-56 at 32b38a93, reusing Account 5's
physical Wigner and localization results.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Fock Wigner.Strip.Interior MeasureTheory Real

theorem implements_squeeze (s : ℝ) (hs : 0 < s) : Implements (phaseSqueeze s) := by
  refine ⟨(waveDilation hs).symm, fun f g z => ?_⟩
  rw [← wignerLp_waveSqueeze hs, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]

theorem implements_translate (w : ℂ) : Implements (fun z => w+z) := by
  have hu : Function.Surjective (waveTranslate 1 w) :=
    (parity_involutive 1 (w.re/2) (w.im/2)).surjective.comp
      (parity_involutive 1 0 0).surjective
  exact ⟨LinearIsometryEquiv.ofSurjective _ hu, fun f g z => wignerLp_waveTranslate 1 w f g z⟩

theorem Implements.intertwines {T : ℂ → ℂ} (hu : Implements T)
    (hm : MeasurePreserving T volume volume) (he : MeasurableEmbedding T)
    {K : Set ℂ} (hk : IsCompact K) (hc : IsCompact (T '' K)) :
    ∃ U : WaveSpace ≃ₗᵢ[ℂ] WaveSpace, ∀ f, localization one_pos hc (U f) =
      U (localization one_pos hk f) := by
  obtain ⟨U,hu⟩ := hu
  refine ⟨U,fun f => ?_⟩
  apply ext_inner_left ℂ
  intro g
  obtain ⟨g,rfl⟩ := U.surjective g
  rw [LinearIsometryEquiv.inner_map_map, localization_inner, localization_inner,
    hm.setIntegral_image_emb he]
  exact integral_congr_ae (Filter.Eventually.of_forall (hu f g))

theorem Implements.affine {A : ℂ ≃ₗ[ℝ] ℂ} (ha : Implements A)
    (hd : LinearMap.det A.toLinearMap = 1) (b : ℂ) {K : Set ℂ} (hk : IsCompact K)
    (hc : IsCompact ((fun z => A z + b) '' K)) :
    ∃ U : WaveSpace ≃ₗᵢ[ℂ] WaveSpace, ∀ f, localization one_pos hc (U f) =
      U (localization one_pos hk f) := by
  have ht : Implements (fun z => A z + b) := by
    simpa only [Function.comp_def, add_comm b] using (implements_translate b).comp ha
  have hm : MeasurePreserving A volume volume := by
    refine ⟨A.toContinuousLinearEquiv.continuous.measurable, ?_⟩
    simpa [hd] using Measure.map_linearMap_addHaar_eq_smul_addHaar volume
      (show LinearMap.det A.toLinearMap ≠ 0 by rw [hd]; exact one_ne_zero)
  exact ht.intertwines ((measurePreserving_add_right volume b).comp hm)
    (A.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addRight b)).measurableEmbedding
    hk hc

#print axioms implements_squeeze
#print axioms implements_translate
#print axioms Implements.affine
end Wigner.Walk
