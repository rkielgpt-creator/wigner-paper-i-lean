module
public import OvalSegmentMean
public import RidgeAssembly

@[expose] public section

/-! Angular cancellation of polynomial ridge symbols on physical Schwartz forms. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Set Filter
open scoped ComplexConjugate SchwartzMap

variable {h : ℝ} (hh : 0 < h) (f g : 𝓢(ℝ, ℂ))

include hh in
theorem wigner_projection_weight_integrable (t : ℝ) (m : ℕ) :
    Integrable (fun z : ℂ => (1 + (lineProjection t z)^2)^m *
      ‖wignerLp h (f.toLp 2) (g.toLp 2) z‖) := by
  rw [← (planeChart_mp t).integrable_comp_emb (planeChart t).measurableEmbedding,
    Measure.volume_eq_prod]
  obtain ⟨C,hC⟩ := wigner_ray_weight hh f g (m+1)
  have hi : Integrable (fun p : ℝ × ℝ => ((1+p.1^2)⁻¹ * (1+p.2^2)⁻¹)*C) (volume.prod volume) :=
    (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq).mul_const C
  refine hi.mono' ?_ ?_
  · have ht : Continuous (lineProjection t) := by unfold lineProjection; fun_prop
    have hv : Measurable (fun z : ℂ => (1 + (lineProjection t z)^2)^m *
        ‖wignerLp h (f.toLp 2) (g.toLp 2) z‖) :=
      ((continuous_const.add (ht.pow 2)).pow m).measurable.mul
        (wignerLp_continuous hh _ _).measurable.norm
    exact (hv.comp (planeChart t).measurable).aestronglyMeasurable
  filter_upwards with p
  simp only [Function.comp_apply, planeChart_apply, lineProjection_ray]
  rw [Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (hC t p.1 p.2) (by positivity)).trans_eq ?_
  have ha : 1 + p.1^2 ≠ 0 := by positivity
  rw [pow_succ]
  field_simp [ha, pow_ne_zero m ha]; ring

include hh in
theorem wigner_radial_weight_integrable (m : ℕ) :
    Integrable (fun z : ℂ => (1 + ‖z‖^2)^m *
      ‖wignerLp h (f.toLp 2) (g.toLp 2) z‖) := by
  have h₁ := wigner_projection_weight_integrable hh f g 0 m
  have h₂ := wigner_projection_weight_integrable hh f g (π/2) m
  simp only [lineProjection, cos_zero, sin_zero, cos_pi_div_two, sin_pi_div_two,
    mul_one, mul_zero, add_zero, zero_add] at h₁ h₂
  refine ((h₁.add h₂).const_mul ((2:ℝ)^m)).mono' ?_ ?_
  · exact (by
      apply Measurable.aestronglyMeasurable
      exact ((continuous_const.add (continuous_norm.pow 2)).pow m).measurable.mul
        (wignerLp_continuous hh _ _).measurable.norm)
  filter_upwards with z
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
  have hz : ‖z‖^2 = z.re^2 + z.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hp : (1+‖z‖^2)^m ≤ 2^m * ((1+z.re^2)^m+(1+z.im^2)^m) := by
    rcases le_total (z.re^2) (z.im^2) with H | H
    · refine (pow_le_pow_left₀ (by positivity) (show 1+‖z‖^2 ≤ 2*(1+z.im^2) by rw [hz]; linarith) m).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
    · refine (pow_le_pow_left₀ (by positivity) (show 1+‖z‖^2 ≤ 2*(1+z.re^2) by rw [hz]; linarith) m).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  rw [← add_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)


private theorem ridgeSymbol_of_polynomial_bound {b : ℝ → ℂ} (hb : Measurable b)
    {B : ℝ} {m : ℕ} (hB : ∀ x, ‖b x‖ ≤ B*(1+x^2)^m) : RidgeSymbol b := by
  refine ⟨hb,m+1,?_⟩
  apply (integrable_inv_one_add_sq.const_mul B).mono'
  · exact hb.norm.mul (by fun_prop) |>.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right (hB x) (by positivity)).trans_eq ?_
  have he : 1+x^2 ≠ 0 := by positivity
  rw [pow_succ]
  field_simp [he, pow_ne_zero m he]
  rw [pow_succ]
  ring

/-- Actual physical ridge forms cancel when the angular pullback is zero. No
bounded operator is attached to the individual polynomial symbols. -/
theorem polynomial_ridge_cancel
    {P : ℝ × ℝ → ℂ} (hm : Measurable P) {B : ℝ} {m : ℕ}
    (hB : ∀ p, ‖P p‖ ≤ B*(1+p.2^2)^m)
    (hc : ∀ z : ℂ, (∫ t in Ioo (-π) π, P (t,lineProjection t z)) = 0) :
    let L := fun t => ∫ x, P (t,x) *
      (rotatedWave hh t f x * conj (rotatedWave hh t g x))
    IntegrableOn L (Ioo (-π) π) ∧ ∫ t in Ioo (-π) π, L t = 0 := by
  intro L
  let S : Set ℝ := Ioo (-π) π
  let W := fun z => wignerLp h (f.toLp 2) (g.toLp 2) z
  let F := fun p : ℝ × ℂ => P (p.1,lineProjection p.1 p.2) * W p.2
  have hC : 0 ≤ B := by simpa using (norm_nonneg (P (0,0))).trans (hB (0,0))
  have hproj : Continuous (fun p : ℝ × ℂ => (p.1,lineProjection p.1 p.2)) := by
    unfold lineProjection
    fun_prop
  have hi : Integrable F ((volume.restrict S).prod volume) := by
    have hW := (wigner_radial_weight_integrable hh f g m).const_mul B
    have hI : Integrable (fun p : ℝ × ℂ => B*((1+‖p.2‖^2)^m * ‖W p.2‖))
        ((volume.restrict S).prod volume) := by
      simpa only [one_mul] using
        (integrableOn_const (C := (1:ℝ)) (s := S)).mul_prod hW
    refine hI.mono' (((hm.comp hproj.measurable).mul
      ((wignerLp_continuous hh _ _).measurable.comp measurable_snd)).aestronglyMeasurable) ?_
    filter_upwards with p
    rw [show F p = _ * _ from rfl, norm_mul, ← mul_assoc]
    have hz : |lineProjection p.1 p.2| ≤ ‖p.2‖ := by
      simpa [Real.dist_eq, dist_zero_right, lineProjection] using Wigner.Oval.dist_lineProjection_le p.1 p.2 0
    have he : (1+(lineProjection p.1 p.2)^2)^m ≤ (1+‖p.2‖^2)^m := by
      apply pow_le_pow_left₀ (by positivity)
      have H := pow_le_pow_left₀ (abs_nonneg _) hz 2
      rw [sq_abs] at H
      linarith
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (hB _).trans (mul_le_mul_of_nonneg_left he hC)
  have he (t : ℝ) : L t = ∫ z, F (t,z) := by
    have hr := ridgeSymbol_of_polynomial_bound (hm.comp (measurable_const.prodMk measurable_id))
      (fun x => hB (t,x))
    simpa only [L,F,W,wignerLp_schwartz,Function.comp_apply,id_eq] using (physical_angular_ridge hh t f g hr).symm
  constructor
  · exact hi.integral_prod_left.congr (Eventually.of_forall fun t => (he t).symm)
  · simp_rw [he]
    rw [integral_integral_swap hi]
    apply integral_eq_zero_of_ae
    filter_upwards with z
    simp only [F, integral_mul_const, hc, zero_mul, Pi.zero_apply]

#print axioms polynomial_ridge_cancel
end Wigner.Fock

