module
public import CarrierSchwartz
public import SchwartzSubgraph
public import CarrierPartsScale

@[expose] public section

/-! Physical Gaussian packets in the arbitrary continuous subgraph of
Lemma 3.4. The normalization uses EntireCarrier and the change of variables
uses the real product coordinates of OvalFlatGaussianFubini. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Real MeasureTheory Set Wigner.Oval Wigner.Fock
open scoped ComplexConjugate SchwartzMap

set_option maxHeartbeats 1600000 in
private theorem centered_density {σ : ℝ} (hσ : 0 < σ) (M x l q p : ℝ) :
    wignerLp 1 (centeredCarrier σ x (σ^2*(l+M))) (centeredCarrier σ x (σ^2*(l-M)))
      (Complex.mk q p) =
    (π:ℂ)⁻¹ * (exp (-((q-x)^2/σ^2) - σ^2*(p-l)^2) : ℂ) *
      Complex.exp (2 * Complex.I * M * ((q-x:ℝ):ℂ)) := by
  have ha : ((√(√(π*σ^2)))⁻¹) * ((√(√(π*σ^2)))⁻¹) = (√(π*σ^2))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  have hs := Complex.ofReal_ne_zero.mpr hσ.ne'
  have ht := Complex.ofReal_ne_zero.mpr (show √(π*σ^2) ≠ 0 by positivity)
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [mul_add,mul_sub]
  simp only [centeredCarrier, dite_eq_left hσ]
  rw [wignerLp_smul,Complex.conj_ofReal,← Complex.ofReal_mul,ha,flatGaussianWave_wigner]
  dsimp only
  rw [flatGaussian_wigner (pow_pos hσ 2),Complex.ofReal_exp,mul_assoc (π:ℂ)⁻¹,
    ← Complex.exp_add, ← mul_assoc]
  congr 1
  · rw [Complex.ofReal_inv]
    field_simp
  · congr 1
    push_cast
    field_simp
    ring

theorem physical_centered_pair {f : ℝ → ℝ} (hf : Continuous f) {σ : ℝ} (hσ : 0 < σ)
    (M x l : ℝ) :
    (∫ z in {z : ℂ | z.im < f z.re},
      wignerLp 1 (centeredCarrier σ x (σ^2*(l+M))) (centeredCarrier σ x (σ^2*(l-M))) z) =
      pairingG f σ M x l := by
  let W := wignerLp 1 (centeredCarrier σ x (σ^2*(l+M))) (centeredCarrier σ x (σ^2*(l-M)))
  have hW : Integrable W := integrable_centeredCarrier hσ _ _ _
  let S := {z : ℂ | z.im < f z.re}
  have hm : MeasurableSet S := measurableSet_lt Complex.continuous_im.measurable
    (hf.measurable.comp Complex.continuous_re.measurable)
  let g := S.indicator W
  have hg : Integrable g := hW.indicator hm
  have mp := Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  have hi : Integrable (fun p : ℝ × ℝ => g (Complex.mk p.1 p.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    simpa only [Function.comp_def,Complex.measurableEquivRealProd_symm_apply] using
      mp.integrable_comp_of_integrable hg
  rw [← integral_indicator hm]
  change (∫ z : ℂ, g z) = _
  rw [← mp.integral_comp' g,Measure.volume_eq_prod]
  simp only [Complex.measurableEquivRealProd_symm_apply]
  change (∫ p : ℝ × ℝ, g (Complex.mk p.1 p.2) ∂volume.prod volume) = _
  rw [integral_prod _ hi, pairingG]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  dsimp only
  rw [← integral_indicator measurableSet_Iio]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [g,S,W,Set.indicator,Set.mem_ofPred_eq,Set.mem_Iio,centered_density hσ]

#print axioms physical_centered_pair

theorem pairingG_packets {f : ℝ → ℝ} (hf : Continuous f) {σ : ℝ} (hσ : 0 < σ)
    (M x l : ℝ) :
    ∃ u v : 𝓢(ℝ, ℂ), subgraphForm f u u = pairingG f σ 0 x (l+M) ∧
      subgraphForm f v v = pairingG f σ 0 x (l-M) ∧
      subgraphForm f u v = pairingG f σ M x l := by
  obtain ⟨u,hu⟩ := centeredCarrier_schwartz σ x (σ^2*(l+M))
  obtain ⟨v,hv⟩ := centeredCarrier_schwartz σ x (σ^2*(l-M))
  refine ⟨u,v,?_,?_,?_⟩
  · rw [subgraphForm_apply,hu]
    simpa only [add_zero,sub_zero] using physical_centered_pair hf hσ 0 x (l+M)
  · rw [subgraphForm_apply,hv]
    simpa only [add_zero,sub_zero] using physical_centered_pair hf hσ 0 x (l-M)
  · rw [subgraphForm_apply,hu,hv]
    exact physical_centered_pair hf hσ M x l

#print axioms pairingG_packets
end Wigner.NegativeCorrection
