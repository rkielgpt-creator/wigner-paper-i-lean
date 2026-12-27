module
public import CoherentToeplitz
public import ExteriorAverage

@[expose] public section

/-! Exact physical coherent compression of the averaged trimmed ridge. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Wigner.Fock Wigner.Strip.Interior
open scoped ComplexConjugate

theorem heat_eq_vacuumDensity (h x : ℝ) : heat h x = vacuumDensity h x := by
  rw [heat, vacuumDensity_eq]
  congr 2
  ring

theorem blur_eq_vacuumSmear (h : ℝ) (j : ℝ → ℝ) (s : ℝ) :
    (blur h j s : ℂ) = vacuumSmear h (fun x => (j x : ℂ)) s := by
  rw [blur, ← integral_complex_ofReal, vacuumSmear]
  rw [← integral_sub_left_eq_self (fun q => (j q : ℂ) * (vacuumDensity h (s-q):ℂ)) volume s]
  apply integral_congr_ae
  filter_upwards with t
  rw [show s-(s-t) = t by ring, ← heat_eq_vacuumDensity, Complex.ofReal_mul, mul_comm]

def meanRidge (j : ℝ × ℝ → ℝ) (z : ℂ) : ℂ :=
  (2*(π : ℂ))⁻¹ * ∫ t in Ioo (-π) π, (j (t,lineProjection t z) : ℂ)

variable {j : ℝ × ℝ → ℝ} (hj : Measurable j) {M : ℝ} (hb : ∀ p, |j p| ≤ M)

include hj in
theorem meanRidge_measurable : Measurable (meanRidge j) := by
  have hc : Continuous (fun p : ℂ × ℝ => (p.2,lineProjection p.2 p.1)) := by
    unfold lineProjection
    fun_prop
  have hm := Complex.continuous_ofReal.measurable.comp (hj.comp hc.measurable)
  exact measurable_const.mul (StronglyMeasurable.integral_prod_right
    (ν := volume.restrict (Ioo (-π) π)) (f := fun z t => (j (t,lineProjection t z):ℂ)) hm.stronglyMeasurable).measurable

include hb in
theorem meanRidge_bound (z : ℂ) : ‖meanRidge j z‖ ≤ M := by
  unfold meanRidge
  rw [norm_mul,norm_inv, show (2*(π:ℂ))=↑(2*π:ℝ) by push_cast; rfl,
    Complex.norm_of_nonneg (by positivity)]
  have h := norm_integral_le_of_norm_le
    (μ := volume.restrict (Ioo (-π) π)) (g := fun _ : ℝ => M)
    (f := fun t => (j (t,lineProjection t z) : ℂ)) (integrable_const _)
    (Eventually.of_forall fun t => by simpa [Complex.norm_real, Real.norm_eq_abs] using hb (t,lineProjection t z))
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [integral_const, Measure.real, Measure.restrict_apply_univ, ← Measure.real,
    Real.volume_real_Ioo, max_eq_left (by linarith [pi_pos]), smul_eq_mul,
    show π - -π = 2*π by ring, inv_mul_cancel_left₀ (by positivity)]

variable {h : ℝ} (hh : 0 < h)

include hh hj hb in
theorem trimmedOp_eq_coherentMean :
    trimmedOp hh hj hb =
      coherentToeplitz hh (meanRidge_measurable hj) (meanRidge_bound hb) := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  rw [trimmedOp, averageOp_inner, coherentToeplitz_inner]
  let μ := volume.restrict (Ioo (-π) π)
  let _ : SFinite (coherentMeasure h) := by unfold coherentMeasure; infer_instance
  let P := fun z => coherentV hh f z * conj (coherentV hh g z)
  have hP : Integrable P (coherentMeasure h) :=
    (coherentV_cross_integrable hh f g).smul_measure ENNReal.ofReal_ne_top
  have hc : Continuous (fun p : ℝ × ℂ => (p.1,lineProjection p.1 p.2)) := by
    unfold lineProjection
    fun_prop
  have hi : Integrable (fun p : ℝ × ℂ => (j (p.1,lineProjection p.1 p.2) : ℂ) * P p.2)
      (μ.prod (coherentMeasure h)) := by
    have he : Integrable (fun _ : ℝ => (1:ℂ)) μ := integrable_const _
    have hp := he.mul_prod hP
    simp only [one_mul] at hp
    refine hp.bdd_mul (c := M) (Complex.continuous_ofReal.measurable.comp (hj.comp hc.measurable)).aestronglyMeasurable ?_
    filter_upwards with p
    simpa [Complex.norm_real, Real.norm_eq_abs] using hb (p.1,lineProjection p.1 p.2)
  have he (t : ℝ) : inner ℂ g (directionOp (blurred_measurable hj h)
      (blurred_bound hh hj hb) hh t f) =
      ∫ z, (j (t,lineProjection t z) : ℂ)*P z ∂coherentMeasure h := by
    let J := fun x => (j (t,x) : ℂ)
    have hJ : Measurable J := Complex.continuous_ofReal.measurable.comp
      (hj.comp (measurable_const.prodMk measurable_id))
    have hbound : ∀ x, ‖J x‖ ≤ M := fun x => by
      simpa [J,Complex.norm_real,Real.norm_eq_abs] using hb (t,x)
    rw [coherentV_ridge_inner hh hJ hbound]
    rw [directionOp, ridgeOperator_inner, ridgeOperator_inner]
    apply integral_congr_ae
    filter_upwards with x
    rw [blurredSymbol, blur_eq_vacuumSmear]
  simp_rw [he]
  change (2*(π:ℂ))⁻¹ * (∫ t, ∫ z, (j (t,lineProjection t z):ℂ)*P z ∂coherentMeasure h ∂μ) =
    ∫ z, meanRidge j z * P z ∂coherentMeasure h
  rw [integral_integral_swap hi]
  simp_rw [integral_mul_const, meanRidge, mul_assoc, ← integral_const_mul]
  rfl

#print axioms heat_eq_vacuumDensity
#print axioms blur_eq_vacuumSmear
#print axioms trimmedOp_eq_coherentMean
/-- The diagonal identity with the real phase-space weight of the
manuscript, on every physical wave. -/
theorem trimmedOp_coherent_diagonal (f : WaveSpace) :
    (inner ℂ f (trimmedOp hh hj hb f)).re =
      ∫ z, (meanRidge j z).re * ‖coherentV hh f z‖^2 ∂coherentMeasure h := by
  rw [trimmedOp_eq_coherentMean hj hb hh, coherentToeplitz_inner]
  have hi : Integrable (fun z => meanRidge j z *
      (coherentV hh f z * conj (coherentV hh f z))) (coherentMeasure h) :=
    ((coherentV_cross_integrable hh f f).smul_measure ENNReal.ofReal_ne_top).bdd_mul
      (meanRidge_measurable hj).aestronglyMeasurable (Eventually.of_forall (meanRidge_bound hb))
  change RCLike.re (∫ z, meanRidge j z * (coherentV hh f z * conj (coherentV hh f z)) ∂coherentMeasure h) = _
  rw [← integral_re hi]
  apply integral_congr_ae
  filter_upwards with z
  change (meanRidge j z * (coherentV hh f z * conj (coherentV hh f z))).re = _
  rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

include hj hb in
/-- The actual coherent-state exterior charge inequality bp:positivecharge,
with the verified Gaussian comparison hypotheses on the trimmed density. -/
theorem exterior_coherent_charge {α v : ℝ × ℝ → ℝ} {d η B : ℝ}
    (hd : 0 < d) (hη : 2*d ≤ η) (hB : 0 ≤ B) (hdB : B*d ≤ 1/4)
    (hv : ∀ θ x y, v (θ,y) ≤ v (θ,x) + |x-y|)
    (hl : ∀ θ x y, j (θ,y) ≤ j (θ,x) + B*|x-y|)
    (hz : ∀ p, v p ≤ η → j p = 0)
    (ha : ∀ p, 0 ≤ α p) (hr : ∀ p, d < v p → j p + 1/4 ≤ α p)
    (f : WaveSpace)
    (hi : ∀ θ, Integrable (fun s => α (θ,s) * ‖oscillatorRotation hh θ f s‖^2))
    (ht : Integrable (lineForm hh α f) (volume.restrict (Ioo (-π) π))) :
    (∫ z, (meanRidge j z).re * ‖coherentV hh f z‖^2 ∂coherentMeasure h) ≤
      (2*π)⁻¹ * (∫ θ in Ioo (-π) π, lineForm hh α f θ) +
        M * √2 * exp (-(d^2/2)/h) * ‖f‖^2 := by
  rw [← trimmedOp_coherent_diagonal hj hb hh f]
  exact exterior_average hh hj hb hd hη hB hdB hv hl hz ha hr f hi ht

#print axioms trimmedOp_coherent_diagonal
#print axioms exterior_coherent_charge
end Wigner.Oval
