module
public import WignerEndpointProperRegionDot
public import CarrierMixtureFubini

@[expose] public section

/-! Actual regional weak mixture on a fixed compact set S. This is the
author's CarrierMixtureFubini derivation with the region and compact
integration set generalized; the Hilbert-space mixture still uses the
actual Schwartz representatives and L² Bochner integral. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Filter Real MeasureTheory Set Wigner.Fock
open scoped ComplexConjugate SchwartzMap

/-- The weak mixture identity follows from the Hilbert space integral
and an L¹ bound on the Wigner transforms of the individual packets. -/
theorem endpointRegionMixture_identity_dot (D : Set ℝ) (f : ℝ → ℝ) {S : Set ℝ}
    (hS : IsCompact S) {ρ C : ℝ}
    {φ : ℝ → 𝓢(ℝ, ℂ)} {w : ℝ → ℂ} {p e : 𝓢(ℝ, ℂ)}
    (hφ : Continuous (fun y => (φ y).toLp 2 (volume : Measure ℝ)))
    (hw : Continuous w)
    (he : e.toLp 2 (volume : Measure ℝ) =
      (ρ:ℂ) • ∫ y in S, w y • (φ y).toLp 2 (volume : Measure ℝ))
    (hb : ∀ y ∈ S,
      (∫ z : ℂ, ‖wignerLp 1 ((φ y).toLp 2) (p.toLp 2) z‖) ≤ C) :
    endpointProperFormDot D f p e =
      (ρ:ℂ) * ∫ y in S, conj (w y) * endpointProperFormDot D f p (φ y) := by
  let μ := (volume : Measure ℝ).restrict (S)
  let ν := (volume : Measure ℂ).restrict (endpointProperRegionDot D f)
  let g (y : ℝ) (z : ℂ) := w y * wignerLp 1 ((φ y).toLp 2) (p.toLp 2) z
  have hcont : Continuous (Function.uncurry g) := by
    apply (hw.comp continuous_fst).mul
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (wignerLp_uniform zero_lt_one ((hφ.comp continuous_fst).tendsto x)
      (tendsto_const_nhds (x := p.toLp 2 (volume : Measure ℝ)))).tendsto_comp
      (wignerLp_continuous zero_lt_one _ _).continuousAt (continuous_snd.tendsto x)
  have hprod : Integrable (Function.uncurry g) (μ.prod ν) := by
    have hm := hcont.aestronglyMeasurable (μ := μ.prod ν)
    refine (integrable_prod_iff hm).mpr ⟨ae_of_all _ (fun y =>
      ((plane_wigner_integrable one_pos (φ y) p).integrableOn.const_mul (w y))), ?_⟩
    have hwin : Integrable w μ := hw.continuousOn.integrableOn_compact hS
    apply (hwin.norm.mul_const C).mono' hm.norm.integral_prod_right'
    filter_upwards [ae_restrict_mem hS.measurableSet] with y hy
    simp only [Function.uncurry, g, norm_mul, integral_const_mul]
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg
      (integral_nonneg fun _ => norm_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (setIntegral_le_integral (plane_wigner_integrable one_pos (φ y) p).norm
      (ae_of_all _ fun _ => norm_nonneg _)).trans (hb y hy)
  have hwi : Integrable (fun y => w y • (φ y).toLp 2 (volume : Measure ℝ)) μ :=
    (hw.smul hφ).continuousOn.integrableOn_compact hS
  have hpoint (z : ℂ) :
      wignerLp 1 (e.toLp 2) (p.toLp 2) z = (ρ:ℂ) * ∫ y, g y z ∂μ := by
    rw [wignerLp_inner, he, inner_smul_right, ← integral_inner hwi]
    simp only [g, wignerLp_inner, inner_smul_right]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    ring
  have hfirst : endpointProperFormDot D f e p =
      (ρ:ℂ) * ∫ y, w y * endpointProperFormDot D f (φ y) p ∂μ := by
    rw [endpointProperForm_apply_dot]
    simp_rw [hpoint]
    rw [integral_const_mul, ← integral_integral_swap hprod]
    simp only [g, integral_const_mul, endpointProperForm_apply_dot, ν]
  rw [endpointProperForm_hermitian_dot D f e p, hfirst, map_mul, Complex.conj_ofReal,
    ← integral_conj]
  simp only [map_mul, ← endpointProperForm_hermitian_dot, μ]


#print axioms endpointRegionMixture_identity_dot
end Wigner.NegativeCorrection
