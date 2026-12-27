module
public import RotatedFilter

@[expose] public section

/-! Abel summation of filtered backprojection in the signed polar convention.
The half is the covering degree. The angular and ramp factors 2π cancel. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Set Topology FourierTransform
open scoped SchwartzMap

def abelLine (s : ℝ) (L P : ℝ → ℂ) : ℂ :=
  ∫ r : ℝ, (|r| : ℝ) * ((Real.exp (-(2*π*s*|r|)) : ℂ) * (𝓕 L r * 𝓕 P (-r)))

theorem abel_polar {F : ℂ → ℂ} (hc : Continuous F) (hi : Integrable F) :
    Tendsto (fun s : ℝ => ∫ t in Ioo (-π) π, ∫ r : ℝ,
      (|r| : ℝ) * ((Real.exp (-(2*π*s*|r|)) : ℂ) * F (circleMap 0 r t)))
      (𝓝[>] 0) (𝓝 (2 * ∫ z, F z)) := by
  let D := fun s : ℝ => fun z : ℂ => (Real.exp (-(2*π*s*‖z‖)) : ℂ) * F z
  have hd (s : ℝ) : Continuous (D s) := by unfold D; fun_prop
  have hb (s : ℝ) (hs : 0 < s) (z : ℂ) : ‖D s z‖ ≤ ‖F z‖ := by
    unfold D
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have ht : Tendsto (fun s => ∫ z, D s z) (𝓝[>] 0) (𝓝 (∫ z, F z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖F z‖)
      (Eventually.of_forall fun s => (hd s).aestronglyMeasurable)
      (Eventually.mono (show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin) fun s hs => Eventually.of_forall (hb s hs))
      hi.norm (Eventually.of_forall fun z => ?_)
    have h : Continuous (fun s => D s z) := by unfold D; fun_prop
    simpa [D] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply (ht.const_mul (2 : ℂ)).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hI := hi.norm.mono' (hd s).aestronglyMeasurable (Eventually.of_forall (hb s hs))
  simpa only [D, norm_circleMap_zero] using (signed_polar (hd s) hI).2.2.symm

theorem abel_backprojection {a φ : ℂ → ℂ} (ha : Integrable a) (hc : Continuous φ)
    (hp : Integrable φ) (hf : Integrable (𝓕 φ)) :
    Tendsto (fun s => (2 : ℂ)⁻¹ * ∫ t in Ioo (-π) π,
      abelLine s (radonSlice a t) (radonSlice φ t))
      (𝓝[>] 0) (𝓝 (∫ z, a z * φ z)) := by
  let F := fun z => 𝓕 a z * 𝓕 φ (-z)
  have hct {b : ℂ → ℂ} (h : Integrable b) : Continuous (𝓕 b) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ h
  have hF : Continuous F := (hct ha).mul ((hct hp).comp continuous_neg)
  have hI : Integrable F := hf.comp_neg.bdd_mul (hct ha).aestronglyMeasurable
    (Eventually.of_forall (Real.norm_fourier_le_integral_norm a))
  have he := (signed_polar hF hI).2.2.symm.trans (plane_fourier_polar ha hc hp hf).2.2
  have ht := (abel_polar hF hI).const_mul ((2 : ℂ)⁻¹)
  rw [he, inv_mul_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0)] at ht
  have hn (t r : ℝ) : circleMap 0 (-r) t = -circleMap 0 r t := by simp [circleMap]
  simp_rw [abelLine, fourier_radonSlice ha, fourier_radonSlice hp, hn]
  exact ht


theorem abel_rotated {K : Set ℂ} (hk : MeasurableSet K) (hv : volume K ≠ ⊤)
    {h : ℝ} (hh : 0 < h) (f g : 𝓢(ℝ, ℂ)) :
    Tendsto (fun s => (2 : ℂ)⁻¹ * ∫ t in Ioo (-π) π,
      abelLine s (chordSlice K t) (rotatedProduct hh t f g))
      (𝓝[>] 0) (𝓝 (∫ z in K, wigner h f g z.re z.im)) := by
  let a := K.indicator fun _ => (1:ℂ)
  have ha : Integrable a := (integrable_indicator_iff hk).mpr (integrableOn_const hv)
  have ht := abel_backprojection ha (wignerLp_continuous hh _ _)
    (plane_wigner_integrable hh f g) (plane_fourier_wigner_integrable hh f g)
  have he (t : ℝ) : 𝓕 (radonSlice (wignerLp h (f.toLp 2) (g.toLp 2)) t) =
      𝓕 (rotatedProduct hh t f g) :=
    funext (Real.fourier_congr_ae (rotated_marginal hh t f g))
  have hK : (∫ z, a z * wignerLp h (f.toLp 2) (g.toLp 2) z) =
      ∫ z in K, wigner h f g z.re z.im := by
    simp_rw [a, ← Set.indicator_mul_left, one_mul, wignerLp_schwartz]
    exact integral_indicator hk
  rw [hK] at ht
  simp_rw [abelLine, he] at ht
  exact ht

#print axioms abel_polar
#print axioms abel_backprojection
#print axioms abel_rotated
end Wigner.Fock
