module
public import RadonFilter

@[expose] public section

/-! Plane Fourier inversion on the actual Schwartz cross Wigner test.
A momentum Fourier transform recovers the correlation at a shifted point.
The second transform is a rescaled Wigner function with a reflected input. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Set Topology FourierTransform
open scoped ComplexConjugate SchwartzMap

theorem fourier_momentum_wigner {h : ℝ} (hh : 0 < h) (f g : 𝓢(ℝ, ℂ)) (q η : ℝ) :
    𝓕 (wigner h f g q) η = correlation f g q (-(π*h*η)) := by
  let S := schwartzSlice f g q
  let B := fun y => 𝐞 (-(y * (π*h*η))) • 𝓕 S y
  have hs : (∫ y, B y) = correlation f g q (-(π*h*η)) := by
    have he := congrArg (fun u : 𝓢(ℝ, ℂ) => u (-(π*h*η)))
      (FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ)) S)
    simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
      neg_neg, Real.fourier_real_eq] at he
    exact he
  have he (p : ℝ) : 𝐞 (-(p * η)) • wigner h f g q p =
      ((π*h:ℝ):ℂ)⁻¹ * B (p/(π*h)) := by
    unfold B S
    rw [wigner_slice hh, show p / (π*h) * (π*h*η) = p*η by have := pi_pos; field_simp]
    simp only [Circle.smul_def, smul_eq_mul, mul_left_comm]
  rw [Real.fourier_real_eq]
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_div B (π*h), hs,
    abs_of_pos (show 0 < π*h by positivity), Complex.real_smul,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (by positivity))]

def reflected (g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := ℝ)) g

theorem plane_wigner_integrable {h : ℝ} (hh : 0 < h) (f g : 𝓢(ℝ, ℂ)) :
    Integrable (wignerLp h (f.toLp 2) (g.toLp 2)) := by
  rw [← (planeChart_mp 0).integrable_comp_emb (planeChart 0).measurableEmbedding]
  have he : (wignerLp h (f.toLp 2) (g.toLp 2)) ∘ planeChart 0 =
      fun qp => wignerLp h (f.toLp 2) (g.toLp 2) (ray 0 qp.1 qp.2) := by
    funext qp
    rw [Function.comp_apply, planeChart_apply]
  rw [he]
  exact wigner_ray_integrable hh f g 0

theorem plane_fourier_wigner {h : ℝ} (hh : 0 < h) (f g : 𝓢(ℝ, ℂ)) (z : ℂ) :
    𝓕 (wignerLp h (f.toLp 2) (g.toLp 2)) z =
      ((π*h:ℝ):ℂ) * wigner h f (reflected g) (-(π*h*z.im)) (π*h*z.re) := by
  have hi := (Real.fourierIntegral_convergent_iff z).mpr (plane_wigner_integrable hh f g)
  rw [← (planeChart_mp 0).integrable_comp_emb (planeChart 0).measurableEmbedding,
    Measure.volume_eq_prod] at hi
  rw [Real.fourier_eq, ← (planeChart_mp 0).integral_comp (planeChart 0).measurableEmbedding,
    Measure.volume_eq_prod]
  refine (integral_prod _ hi).trans ?_
  have hq (q p : ℝ) : inner ℝ (ray 0 q p) z = q*z.re + p*z.im := by
    change (z * conj (ray 0 q p)).re = _
    simp [ray, coordinate, circleMap]
    ring
  have hR (q p : ℝ) : ray 0 q p = coordinate q p := by simp [ray, circleMap]
  rw [wigner_fourier hh, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (by positivity)),
    mul_div_cancel_left₀ _ (show π*h ≠ 0 by positivity), Real.fourier_real_eq]
  apply integral_congr_ae
  filter_upwards with q
  have hr (u : ℝ) : reflected g u = g (-u) := rfl
  have hcorr : correlation f (reflected g) (-(π*h*z.im)) q =
      correlation f g q (-(π*h*z.im)) := by
    simp only [correlation, hr, add_comm, neg_sub]
  rw [hcorr, ← fourier_momentum_wigner hh, Real.fourier_real_eq]
  simp only [Function.comp_apply, planeChart_apply, hq, neg_add, AddChar.map_add_eq_mul, mul_smul]
  simp only [wignerLp_schwartz, hR, coordinate, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero, zero_add,
    Circle.smul_def, integral_smul]

theorem plane_fourier_wigner_integrable {h : ℝ} (hh : 0 < h) (f g : 𝓢(ℝ, ℂ)) :
    Integrable (𝓕 (wignerLp h (f.toLp 2) (g.toLp 2))) := by
  let R := planeRotation (π/2)
  have hi := (plane_wigner_integrable hh f (reflected g)).comp_smul
    (show π*h ≠ 0 by positivity)
  have ht := (R.measurePreserving.integrable_comp_emb R.toHomeomorph.measurableEmbedding).mpr hi
  have he (z : ℂ) : R z = Complex.I * z := by
    change circleMap 0 1 (π/2) * z = _
    congr 1
    apply Complex.ext <;> simp [circleMap_zero_re, circleMap_zero_im]
  refine (ht.const_mul ((π*h:ℝ):ℂ)).congr (Eventually.of_forall fun z => ?_)
  rw [plane_fourier_wigner hh]
  simp [Function.comp_apply, wignerLp_schwartz, he, Complex.real_smul]

theorem physical_filtered_radon {K : Set ℂ} (hk : MeasurableSet K) (hv : volume K ≠ ⊤)
    {h : ℝ} (hh : 0 < h) (f g : 𝓢(ℝ, ℂ)) :
    (2 * (π:ℂ))⁻¹ * (∫ t in 0..2*π, betaPair K (fun z => wigner h f g z.re z.im) t) =
      ∫ z in Kᶜ, wigner h f g z.re z.im := by
  have he := (radon_full_turn hk hv (wignerLp_continuous hh _ _)
    (plane_wigner_integrable hh f g) (plane_fourier_wigner_integrable hh f g)).2
  have hx := funext (wignerLp_schwartz h f g)
  exact Eq.mp (congrArg (fun φ : ℂ → ℂ =>
    (2 * (π:ℂ))⁻¹ * (∫ t in 0..2*π, betaPair K φ t) = ∫ z in Kᶜ, φ z) hx) he

#print axioms fourier_momentum_wigner
#print axioms plane_wigner_integrable
#print axioms plane_fourier_wigner
#print axioms plane_fourier_wigner_integrable
#print axioms physical_filtered_radon
end Wigner.Fock
