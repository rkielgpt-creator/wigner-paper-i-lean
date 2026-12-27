module
public import WeylCoords

@[expose] public section

/-!
# Plancherel for the planar Weyl kernel on Schwartz symbols
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's setup.tex 13-18 at 51e85f4e, using Account 5's oscillation convention.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Fock MeasureTheory Real FourierTransform
open scoped SchwartzMap

/-- Restrict the symbol to a line of constant position. -/
private def symbolSlice (a : 𝓢(ℂ, ℂ)) (q : ℝ) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (g := fun p : ℝ => (⟨q,p⟩ : ℂ))
    (by simp only [Complex.mk_eq_add_mul_I]; fun_prop)
    (show Isometry (fun p : ℝ => (⟨q,p⟩ : ℂ)) from by
      apply Isometry.of_dist_eq
      intro x y
      simp [Complex.dist_eq_re_im, Real.dist_eq, Real.sqrt_sq_eq_abs]).antilipschitzWith a

private theorem kernelSlice_norm_sq_apply {h : ℝ} (hh : 0 < h)
    (a : 𝓢(ℂ, ℂ)) (q t : ℝ) :
    ‖kernelSlice h a q t‖^2 =
      ((2*π*h)⁻¹)^2 * ‖𝓕 (symbolSlice a q) (t/(2*π*h))‖^2 := by
  have he : (∫ p : ℝ, a ⟨q,p⟩ * Fock.oscillation h p t) =
      𝓕 (symbolSlice a q) (t/(2*π*h)) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with p
    rw [Fock.oscillation, smul_eq_mul, mul_comm, ← Complex.ofReal_neg,
      show -(p*t/h) = -2*π*p*(t/(2*π*h)) by have := pi_pos; field_simp]
    rfl
  rw [kernelSlice, he, norm_mul, norm_inv, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_of_nonneg (by positivity), mul_pow]

private theorem kernelSlice_integrable_sq {h : ℝ} (hh : 0 < h)
    (a : 𝓢(ℂ, ℂ)) (q : ℝ) :
    Integrable (fun t : ℝ => ‖kernelSlice h a q t‖^2) := by
  let S := 𝓕 (symbolSlice a q)
  have hS : Integrable (fun t : ℝ => ‖S t‖^2) :=
    (memLp_two_iff_integrable_sq_norm S.continuous.aestronglyMeasurable).mp
      (S.memLp 2 (by norm_num))
  simp_rw [kernelSlice_norm_sq_apply hh]
  exact ((integrable_comp_div_iff _ (show 2*π*h ≠ 0 by positivity)).mpr hS).const_mul _

theorem kernelSlice_norm_sq {h : ℝ} (hh : 0 < h) (a : 𝓢(ℂ, ℂ)) (q : ℝ) :
    (∫ t : ℝ, ‖kernelSlice h a q t‖^2) =
      (2*π*h)⁻¹ * ∫ p : ℝ, ‖a ⟨q,p⟩‖^2 := by
  have hc : 0 < 2*π*h := by positivity
  simp_rw [kernelSlice_norm_sq_apply hh]
  rw [integral_const_mul, Measure.integral_comp_div (fun t => ‖𝓕 (symbolSlice a q) t‖^2),
    abs_of_pos hc, smul_eq_mul, SchwartzMap.integral_norm_sq_fourier,
    sq ((2*π*h)⁻¹), mul_assoc, inv_mul_cancel_left₀ hc.ne']
  rfl

private theorem weylKernel_measurable (h : ℝ) (a : 𝓢(ℂ, ℂ)) :
    StronglyMeasurable (weylKernel h a) := by
  let F := fun z : ℝ × ℝ => fun p : ℝ =>
    a ⟨(z.1+z.2)/2,p⟩ * Fock.oscillation h p (z.2-z.1)
  have hF : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F Fock.oscillation
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  exact stronglyMeasurable_const.mul hF.stronglyMeasurable.integral_prod_right

private theorem symbol_integrable_sq (a : 𝓢(ℂ, ℂ)) :
    Integrable (fun z : ℝ × ℝ => ‖a ⟨z.1,z.2⟩‖^2) (volume.prod volume) := by
  have hi : Integrable (fun z : ℂ => ‖a z‖^2) :=
    (memLp_two_iff_integrable_sq_norm a.continuous.aestronglyMeasurable).mp
      (a.memLp 2 (by norm_num))
  have mp := MeasurePreserving.symm _ Complex.volume_preserving_equiv_real_prod
  exact (mp.integrable_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr hi

private theorem kernelSlice_integrable_plane {h : ℝ} (hh : 0 < h) (a : 𝓢(ℂ, ℂ)) :
    Integrable (fun u : ℝ × ℝ => ‖kernelSlice h a u.1 u.2‖^2) (volume.prod volume) := by
  have hm : StronglyMeasurable (fun u : ℝ × ℝ => kernelSlice h a u.1 u.2) := by
    simpa only [Function.comp_def, weylKernel_coords] using
      (weylKernel_measurable h a).comp_measurable kernelCoords_embedding.measurable
  have hms : StronglyMeasurable (fun u : ℝ × ℝ => ‖kernelSlice h a u.1 u.2‖^2) :=
    hm.norm.pow 2
  refine (integrable_prod_iff hms.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact ae_of_all _ (kernelSlice_integrable_sq hh a)
  · simp only [norm_pow, norm_norm, kernelSlice_norm_sq hh]
    exact (symbol_integrable_sq a).integral_prod_left.const_mul _

theorem weylKernel_memLp {h : ℝ} (hh : 0 < h) (a : 𝓢(ℂ, ℂ)) :
    MemLp (weylKernel h a) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (weylKernel_measurable h a).aestronglyMeasurable,
    ← kernelCoords_preserving.integrable_comp_emb kernelCoords_embedding]
  simp only [Function.comp_def, weylKernel_coords]
  exact kernelSlice_integrable_plane hh a

theorem weylKernel_norm_sq {h : ℝ} (hh : 0 < h) (a : 𝓢(ℂ, ℂ)) :
    (∫ z : ℝ × ℝ, ‖weylKernel h a z‖^2) =
      (2*π*h)⁻¹ * ∫ z : ℂ, ‖a z‖^2 := by
  have mp := MeasurePreserving.symm _ Complex.volume_preserving_equiv_real_prod
  rw [← kernelCoords_preserving.integral_comp kernelCoords_embedding, ← mp.integral_comp']
  simp only [weylKernel_coords, Complex.measurableEquivRealProd_symm_apply]
  refine (integral_prod _ (kernelSlice_integrable_plane hh a)).trans ?_
  refine Eq.trans ?_ (congrArg ((2*π*h)⁻¹ * ·) (integral_prod _ (symbol_integrable_sq a)).symm)
  simp_rw [kernelSlice_norm_sq hh, integral_const_mul]

#print axioms kernelSlice_norm_sq
#print axioms weylKernel_memLp
#print axioms weylKernel_norm_sq
end Wigner.Walk
