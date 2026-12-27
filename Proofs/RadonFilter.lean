module
public import FourierPolar
public import PlaneChart

@[expose] public section

/-!
Distributional filtered Radon reconstruction for plane masks.
The Fourier character is exp(-2 π i x r), hence the derivative of the
Hilbert transform has multiplier 2 π |r|. This file uses that multiplier
as the definition of the filter, without any principal-value assertion.
-/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Set Topology FourierTransform
open scoped ComplexConjugate SchwartzMap

def radonSlice (a : ℂ → ℂ) (t q : ℝ) : ℂ := ∫ p, a (ray t q p)

theorem radonSlice_integrable {a : ℂ → ℂ} (ha : Integrable a) (t : ℝ) :
    Integrable (radonSlice a t) := by
  rw [← (planeChart_mp t).integrable_comp_emb (planeChart t).measurableEmbedding,
    Measure.volume_eq_prod] at ha
  unfold radonSlice
  simpa only [Function.comp_apply, planeChart_apply] using ha.integral_prod_left

private theorem phase_projection (z : ℂ) (t r : ℝ) :
    inner ℝ z (circleMap 0 r t) = lineProjection t z * r := by
  change (circleMap 0 r t * conj z).re = _
  rw [Complex.mul_re, circleMap_zero_re, circleMap_zero_im, Complex.conj_re, Complex.conj_im,
    lineProjection]
  ring

theorem fourier_radonSlice {a : ℂ → ℂ} (ha : Integrable a) (t r : ℝ) :
    𝓕 (radonSlice a t) r = 𝓕 a (circleMap 0 r t) := by
  have hi := (Real.fourierIntegral_convergent_iff (circleMap 0 r t)).mpr ha
  rw [← (planeChart_mp t).integrable_comp_emb (planeChart t).measurableEmbedding,
    Measure.volume_eq_prod] at hi
  rw [Real.fourier_real_eq, Real.fourier_eq,
    ← (planeChart_mp t).integral_comp (planeChart t).measurableEmbedding,
    Measure.volume_eq_prod]
  refine Eq.trans ?_ (integral_prod _ hi).symm
  simp only [Function.comp_apply, planeChart_apply, phase_projection, lineProjection_ray,
    radonSlice, Circle.smul_def, integral_smul]

/-- Bilinear action of the ramp filter on a line, with the test frequency reflected. -/
def rampPair (L ψ : ℝ → ℂ) : ℂ :=
  (2 * (π : ℂ)) * ∫ r : ℝ, (|r| : ℝ) * (𝓕 L r * 𝓕 ψ (-r))

theorem filtered_radon {a φ : ℂ → ℂ} (ha : Integrable a) (hc : Continuous φ)
    (hp : Integrable φ) (hf : Integrable (𝓕 φ)) :
    (∀ᵐ t ∂volume.restrict (Ioo (-π) π),
      Integrable (fun r : ℝ => (|r| : ℝ) * (𝓕 (radonSlice a t) r * 𝓕 (radonSlice φ t) (-r)))) ∧
    IntegrableOn (fun t => rampPair (radonSlice a t) (radonSlice φ t)) (Ioo (-π) π) ∧
    (∫ t in Ioo (-π) π, rampPair (radonSlice a t) (radonSlice φ t)) =
      (2 * (π : ℂ)) * (2 * ∫ z, a z * φ z) := by
  obtain ⟨h1, h2, h3⟩ := plane_fourier_polar ha hc hp hf
  have hn (t r : ℝ) : circleMap 0 (-r) t = -circleMap 0 r t := by simp [circleMap]
  simp_rw [rampPair, fourier_radonSlice ha, fourier_radonSlice hp, hn]
  refine ⟨h1, Integrable.const_mul h2 _, ?_⟩
  rw [integral_const_mul, h3]

/-- The geometric chord data, also meaningful for nonconvex measurable masks. -/
def chordSlice (K : Set ℂ) := radonSlice (K.indicator fun _ => (1:ℂ))

/-- Action of the complementary filter 1 - ΛL/2 on the projected test. -/
def betaPair (K : Set ℂ) (φ : ℂ → ℂ) (t : ℝ) : ℂ :=
  (∫ x, radonSlice φ t x) - (2:ℂ)⁻¹ * rampPair (chordSlice K t) (radonSlice φ t)

theorem integral_radonSlice {φ : ℂ → ℂ} (hp : Integrable φ) (t : ℝ) :
    (∫ x, radonSlice φ t x) = ∫ z, φ z := by
  have he := fourier_radonSlice hp t 0
  simpa only [Real.fourier_eq', circleMap_zero_radius, Function.const_apply, inner_zero_right, mul_zero,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] using he

theorem radon_complement {K : Set ℂ} (hk : MeasurableSet K) (hv : volume K ≠ ⊤)
    {φ : ℂ → ℂ} (hc : Continuous φ) (hp : Integrable φ) (hf : Integrable (𝓕 φ)) :
    IntegrableOn (betaPair K φ) (Ioo (-π) π) ∧
    (2 * (π:ℂ))⁻¹ * (∫ t in Ioo (-π) π, betaPair K φ t) = ∫ z in Kᶜ, φ z := by
  let a := K.indicator fun _ => (1:ℂ)
  have ha : Integrable a := (integrable_indicator_iff hk).mpr (integrableOn_const hv)
  obtain ⟨_, hi, he⟩ := filtered_radon ha hc hp hf
  have hK : (∫ z, a z * φ z) = ∫ z in K, φ z := by
    simp_rw [a, ← Set.indicator_mul_left, one_mul]
    exact integral_indicator hk
  rw [hK] at he
  have h₁ : IntegrableOn (fun _ : ℝ => ∫ z, φ z) (Ioo (-π) π) := integrableOn_const
  have h₂ := Integrable.const_mul hi (2:ℂ)⁻¹
  unfold betaPair chordSlice
  simp_rw [integral_radonSlice hp]
  refine ⟨Integrable.sub h₁ h₂, ?_⟩
  rw [integral_sub h₁ h₂, setIntegral_const, Real.volume_real_Ioo, max_eq_left (by linarith [pi_pos]),
    Complex.real_smul, integral_const_mul, he, ← integral_add_compl hk hp]
  have hn : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  push_cast
  field_simp
  ring

theorem chordSlice_eq_length {K : Set ℂ} (hk : MeasurableSet K) (t q : ℝ) :
    chordSlice K t q = (volume.real {p | ray t q p ∈ K} : ℂ) := by
  have hc : Continuous (ray t q) := by unfold ray coordinate; fun_prop
  have hm : MeasurableSet ((ray t q) ⁻¹' K) := hc.measurable hk
  unfold chordSlice radonSlice
  simp_rw [← Set.indicator_comp_right (ray t q)]
  rw [integral_indicator hm]
  simp only [Function.comp_apply, setIntegral_const, Complex.real_smul, mul_one]
  rfl

theorem radon_full_turn {K : Set ℂ} (hk : MeasurableSet K) (hv : volume K ≠ ⊤)
    {φ : ℂ → ℂ} (hc : Continuous φ) (hp : Integrable φ) (hf : Integrable (𝓕 φ)) :
    IntervalIntegrable (betaPair K φ) volume 0 (2*π) ∧
    (2 * (π:ℂ))⁻¹ * (∫ t in 0..2*π, betaPair K φ t) = ∫ z in Kᶜ, φ z := by
  obtain ⟨hi,he⟩ := radon_complement hk hv hc hp hf
  have per : Function.Periodic (betaPair K φ) (2*π) := by
    intro t
    have e (a : ℂ → ℂ) : radonSlice a (t+2*π) = radonSlice a t := by
      funext x
      simp only [radonSlice, ray, (periodic_circleMap 0 1) t]
    simp only [betaPair, chordSlice, e]
  have hs : -π + 2*π = π := by ring
  have hl : -π ≤ π := by linarith [pi_pos]
  have h₀ : IntervalIntegrable (betaPair K φ) volume (-π) (-π + 2*π) := by
    rw [hs, intervalIntegrable_iff_integrableOn_Ioo_of_le hl]
    exact hi
  have tr := per.intervalIntegral_add_eq (-π) 0
  rw [hs, zero_add, intervalIntegral.integral_of_le hl, integral_Ioc_eq_integral_Ioo] at tr
  exact ⟨per.intervalIntegrable (by positivity) h₀ _ _, by rw [← tr, he]⟩

theorem radon_schwartz {K : Set ℂ} (hk : IsCompact K) (φ : 𝓢(ℂ, ℂ)) :
    (2 * (π:ℂ))⁻¹ * (∫ t in 0..2*π, betaPair K φ t) = ∫ z in Kᶜ, φ z :=
  (radon_full_turn hk.measurableSet hk.measure_lt_top.ne φ.continuous φ.integrable
    (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 φ).integrable)).2

#print axioms radonSlice_integrable
#print axioms fourier_radonSlice
#print axioms filtered_radon
#print axioms radon_complement
#print axioms chordSlice_eq_length
#print axioms radon_full_turn
#print axioms radon_schwartz
end Wigner.Fock
