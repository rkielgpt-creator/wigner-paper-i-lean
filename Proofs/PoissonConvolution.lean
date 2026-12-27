module
public import PoissonRamp

@[expose] public section

/-!
Abel regularization of the Radon filter as an ordinary convolution.
Both inputs can be arbitrary complex L¹ functions on the line. Two
bilinear Fourier integral interchanges are used with the reflected
test frequency, in the exp(-2πixr) convention.
-/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Set Topology FourierTransform

private theorem line_transform_cont {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

private theorem line_bilin {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ r, 𝓕 f r * g r) = ∫ u, f u * 𝓕 g u := by
  simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ ℝ)
    continuous_fourierChar continuous_inner hf hg

private theorem line_inverse_pair {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ r, f r * 𝓕 g (-r)) = ∫ x, 𝓕⁻ f x * g x := by
  have h := line_bilin hf hg.comp_neg
  rw [← Real.fourierInv_eq_fourier_comp_neg] at h
  simp_rw [Real.fourierInv_eq_fourier_neg] at h
  refine h.symm.trans ?_
  rw [← integral_neg_eq_self (fun x => 𝓕 f x * g (-x)) volume]
  simp only [neg_neg, Real.fourierInv_eq_fourier_neg]

theorem poissonRamp_mul_integrable {s : ℝ} (hs : 0 < s) {L : ℝ → ℂ} (hL : Integrable L) :
    Integrable (fun r => poissonRamp s r * 𝓕 L r) :=
  (poissonRamp_integrable hs).mul_bdd (line_transform_cont hL).aestronglyMeasurable
    (Eventually.of_forall (Real.norm_fourier_le_integral_norm L))

private theorem translated_ramp {s : ℝ} (hs : 0 < s) (x u : ℝ) :
    𝓕 (fun r : ℝ => 𝐞 (r*x) • poissonRamp s r) u =
      (((s^2-(x-u)^2)/(π*(s^2+(x-u)^2)^2):ℝ):ℂ) := by
  rw [← poissonRamp_inverse hs, Real.fourier_real_eq, Real.fourierInv_eq]
  apply integral_congr_ae
  filter_upwards with r
  rw [Real.inner_apply, show r*(x-u) = -(r*u) + r*x by ring,
    AddChar.map_add_eq_mul, mul_smul]

theorem poissonRamp_convolution {s : ℝ} (hs : 0 < s) {L : ℝ → ℂ}
    (hL : Integrable L) (x : ℝ) :
    𝓕⁻ (fun r => poissonRamp s r * 𝓕 L r) x =
      ∫ u : ℝ, L u * (((s^2-(x-u)^2)/(π*(s^2+(x-u)^2)^2):ℝ):ℂ) := by
  have hi : Integrable (fun r : ℝ => 𝐞 (r*x) • poissonRamp s r) := by
    simpa only [Real.inner_apply, mul_neg, neg_neg] using
      (Real.fourierIntegral_convergent_iff (-x)).mpr (poissonRamp_integrable hs)
  simp_rw [← translated_ramp hs x]
  rw [← line_bilin hL hi, Real.fourierInv_eq]
  apply integral_congr_ae
  filter_upwards with r
  rw [Real.inner_apply, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
  ring

theorem abelLine_convolution {s : ℝ} (hs : 0 < s) {L P : ℝ → ℂ}
    (hL : Integrable L) (hP : Integrable P) :
    (∫ r : ℝ, (|r| : ℝ) * ((Real.exp (-(2*π*s*|r|)) : ℂ) * (𝓕 L r * 𝓕 P (-r)))) =
      (2 * (π:ℂ))⁻¹ * ∫ x : ℝ,
        (∫ u : ℝ, L u * (((s^2-(x-u)^2)/(π*(s^2+(x-u)^2)^2):ℝ):ℂ)) * P x := by
  simp_rw [← poissonRamp_convolution hs hL]
  rw [← line_inverse_pair (poissonRamp_mul_integrable hs hL) hP, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  rw [poissonRamp, Complex.ofReal_exp]
  push_cast
  simp only [neg_mul]
  field_simp

/-- Absolute convergence of the frequency integral, the convolution at every
point, the jointly integrated kernel, and the resulting projected pairing. -/
theorem abelLine_convolution_integrable {s : ℝ} (hs : 0 < s) {L P : ℝ → ℂ}
    (hL : Integrable L) (hP : Integrable P) :
    let K := fun y : ℝ => (((s^2-y^2)/(π*(s^2+y^2)^2):ℝ):ℂ)
    Integrable (fun r : ℝ => (|r| : ℝ) * ((Real.exp (-(2*π*s*|r|)) : ℂ) *
      (𝓕 L r * 𝓕 P (-r)))) ∧
    (∀ x : ℝ, Integrable (fun u => L u * K (x-u))) ∧
    Integrable (fun p : ℝ × ℝ => L p.1 * K (p.2-p.1) * P p.2) ∧
    Integrable (fun x => (∫ u, L u * K (x-u)) * P x) := by
  intro K
  have hb (y : ℝ) : ‖K y‖ ≤ ∫ r, ‖poissonRamp s r‖ := by
    unfold K
    rw [← poissonRamp_inverse hs, Real.fourierInv_eq_fourier_neg]
    exact Real.norm_fourier_le_integral_norm _ _
  have hc : Continuous K := by
    have he : K = fun y => 𝓕 (poissonRamp s) (-y) := by
      funext y
      rw [← Real.fourierInv_eq_fourier_neg, poissonRamp_inverse hs]
    rw [he]
    exact (line_transform_cont (poissonRamp_integrable hs)).comp continuous_neg
  have hd : Integrable (fun p : ℝ × ℝ => L p.1 * K (p.2-p.1) * P p.2)
      (volume.prod volume) := by
    have hkc : Continuous (fun p : ℝ × ℝ => K (p.2-p.1)) :=
      hc.comp (continuous_snd.sub continuous_fst)
    have h := (hL.mul_prod hP).mul_bdd hkc.aestronglyMeasurable
      (Eventually.of_forall fun p => hb (p.2-p.1))
    exact h.congr (Eventually.of_forall fun _ => mul_right_comm _ _ _)
  refine ⟨?_, fun x => ?_, by rw [Measure.volume_eq_prod]; exact hd, ?_⟩
  · have hi := (poissonRamp_mul_integrable hs hL).mul_bdd
      ((line_transform_cont hP).comp continuous_neg).aestronglyMeasurable
      (Eventually.of_forall fun r => Real.norm_fourier_le_integral_norm P (-r))
    refine (hi.const_mul (2*(π:ℂ))⁻¹).congr (Eventually.of_forall fun r => ?_)
    have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
    simp only [Function.comp_apply, poissonRamp, Complex.ofReal_exp]
    push_cast
    simp only [neg_mul]
    field_simp
  · exact hL.mul_bdd (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun u => hb (x-u))
  · simpa only [integral_mul_const] using hd.integral_prod_right

#print axioms poissonRamp_mul_integrable
#print axioms poissonRamp_convolution
#print axioms abelLine_convolution
#print axioms abelLine_convolution_integrable
end Wigner.Fock
