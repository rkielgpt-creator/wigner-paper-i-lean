module
public import OvalAngularSeparation

@[expose] public section

/-! Exact half-line integrals for the tangent kernels obtained by comparing
outward displacements d and 2d from a positive radial graph. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Wigner.Fock
open scoped NNReal Pointwise

def angularTangentKernel (z : ℂ) (x : ℝ) : ℂ :=
  (z*x - 1)⁻¹ - (z*x - 2)⁻¹

private theorem angular_tangent_slit {z : ℂ} (hz : z.im ≠ 0) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (a:ℂ) - z*x ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hx : x = 0
  · left
    simpa [hx] using ha
  · right
    simpa using mul_ne_zero hz hx

theorem angularTangentKernel_integrable {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (angularTangentKernel z) := by
  let C := 1 + (1+‖z‖) / |z.im|
  have hIm : 0 < |z.im| := abs_pos.mpr hz
  have hC : 0 < C := by unfold C; positivity
  have hb (x a : ℝ) (ha : 1 ≤ a) : 1 + |x| ≤ C * ‖z*x - (a:ℂ)‖ := by
    have ha' : 0 ≤ a := by linarith
    have h1 := Complex.abs_im_le_norm (z*x - (a:ℂ))
    simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
      mul_zero,zero_add,sub_zero,abs_mul] at h1
    have h2 := norm_sub_norm_le (a:ℂ) (z*x)
    rw [norm_sub_rev, Complex.norm_of_nonneg ha',norm_mul,Complex.norm_real,Real.norm_eq_abs] at h2
    have h3 : (1+‖z‖)*|x| ≤ ((1+‖z‖)/|z.im|) * ‖z*x - (a:ℂ)‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hIm]
      exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_left h1
        (show 0 ≤ 1+‖z‖ by positivity))
    unfold C
    linarith
  have h1 (x : ℝ) : 1+|x| ≤ C * ‖z*x-1‖ := by simpa using hb x 1 le_rfl
  have h2 (x : ℝ) : 1+|x| ≤ C * ‖z*x-2‖ := by simpa using hb x 2 (by norm_num)
  have hn1 (x : ℝ) : 0 < ‖z*x-1‖ :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) (h1 x)) hC.le
  have hn2 (x : ℝ) : 0 < ‖z*x-2‖ :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) (h2 x)) hC.le
  refine (integrable_inv_one_add_sq.const_mul (C^2)).mono' ?_ (Eventually.of_forall ?_)
  · exact (show Measurable (angularTangentKernel z) by unfold angularTangentKernel; fun_prop).aestronglyMeasurable
  · intro x
    unfold angularTangentKernel
    rw [inv_sub_inv (norm_pos_iff.mp (hn1 x)) (norm_pos_iff.mp (hn2 x)),
      sub_sub_sub_cancel_left, norm_div, norm_mul,show (1:ℂ)-2 = -1 by norm_num,
      norm_neg,norm_one,← div_eq_mul_inv,div_le_div_iff₀ (mul_pos (hn1 x) (hn2 x)) (by positivity)]
    calc
      _ ≤ (1+|x|)*(1+|x|) := by nlinarith [abs_nonneg x,sq_abs x]
      _ ≤ _ := (mul_le_mul (h1 x) (h2 x) (by positivity) (by positivity)).trans_eq (by ring)

private theorem angular_tangent_log_limit {z : ℂ} (hz : z.im ≠ 0) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => Complex.log ((a:ℂ)-z*x) - ↑(log x)) atTop
      (𝓝 (Complex.log (-z))) := by
  have h : Tendsto (fun x : ℝ => (↑(a/x) : ℂ) - z) atTop (𝓝 (-z)) := by
    simpa only [Complex.ofReal_zero,zero_sub,id_eq] using
      (((tendsto_const_nhds (x := a)).div_atTop (tendsto_id (α := ℝ))).ofReal.sub_const z)
  have hn : -z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    right
    simpa using hz
  refine ((Complex.differentiableAt_log hn).continuousAt.tendsto.comp h).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hx' : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have he : ((↑(a/x) : ℂ)-z)*x = (a:ℂ)-z*x := by
    rw [sub_mul, Complex.ofReal_div, div_mul_cancel₀ _ hx']
  have hn' : (↑(a/x) : ℂ)-z ≠ 0 := left_ne_zero_of_mul
    (show ((↑(a/x) : ℂ)-z)*x ≠ 0 from he.symm ▸ Complex.slitPlane_ne_zero
      (angular_tangent_slit hz ha x))
  rw [Function.comp_apply,← he,Complex.log_mul_ofReal x hx _ hn',add_sub_cancel_left]

theorem angularTangentKernel_integral_pos {z : ℂ} (hz : z.im ≠ 0) :
    (∫ x in Ioi (0:ℝ), angularTangentKernel z x) = ↑(log 2) / z := by
  let P := fun x : ℝ => (Complex.log (1-z*x) - Complex.log (2-z*x)) / z
  have hz' : z ≠ 0 := by intro h; exact hz (by rw [h,Complex.zero_im])
  have hd (x : ℝ) : HasDerivAt P (angularTangentKernel z x) x := by
    have h1 : 1-z*x ∈ Complex.slitPlane := by simpa using angular_tangent_slit hz zero_lt_one x
    have h2 : 2-z*x ∈ Complex.slitPlane :=
      by simpa using angular_tangent_slit hz (by norm_num : (0:ℝ) < 2) x
    have h := (hasDerivAt_id' x).ofReal_comp.const_mul z
    have hi := (((h.const_sub 1).clog_real h1).fun_sub ((h.const_sub 2).clog_real h2)).div_const z
    convert hi using 1
    unfold angularTangentKernel
    rw [Complex.ofReal_one,mul_one,← neg_sub 1,← neg_sub 2,inv_neg,inv_neg]
    have hn1 := Complex.slitPlane_ne_zero h1
    have hn2 := Complex.slitPlane_ne_zero h2
    field_simp
  have hl : Tendsto P atTop (𝓝 0) := by
    have h := ((angular_tangent_log_limit hz zero_lt_one).sub
      (angular_tangent_log_limit hz (by norm_num : (0:ℝ) < 2))).div_const z
    simpa only [P,Complex.ofReal_one,Complex.ofReal_ofNat,sub_sub_sub_cancel_right,
      sub_self,zero_div] using h
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x)
    (angularTangentKernel_integrable hz).integrableOn hl]
  simp [P,neg_div]

theorem angularTangentKernel_integral_neg {z : ℂ} (hz : z.im ≠ 0) :
    (∫ x in Iic (0:ℝ), angularTangentKernel z x) = -(↑(log 2) / z) := by
  have h := integral_comp_neg_Ioi 0 (angularTangentKernel z)
  rw [neg_zero] at h
  have he (x : ℝ) : angularTangentKernel z (-x) = angularTangentKernel (-z) x := by
    simp [angularTangentKernel]
  rw [← h]
  simp_rw [he]
  rw [angularTangentKernel_integral_pos (by simpa using hz : (-z).im ≠ 0),div_neg]

#print axioms angularTangentKernel_integral_pos
#print axioms angularTangentKernel_integral_neg
end Wigner.Oval
end
