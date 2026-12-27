module
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-! Entire Gaussian half-line integrals and their zero-width limit. -/
noncomputable section
namespace Wigner.Oval
open Real Filter Set Topology MeasureTheory

def flatJ (l σ : ℝ) (w : ℂ) : ℂ :=
  ∫ s in Ioi (0:ℝ), Complex.exp ((2:ℂ) * l * (w - s) - (σ:ℂ)^2 * (w - s)^2)

variable {l σ : ℝ} {w : ℂ}

theorem flatJ_exp_norm (l σ : ℝ) (w : ℂ) (s : ℝ) :
    ‖Complex.exp ((2:ℂ) * l * (w - s) - (σ:ℂ)^2 * (w - s)^2)‖ =
      exp (2*l*(w.re-s) - σ^2*(w.re-s)^2 + σ^2*w.im^2) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [sq,Complex.sub_re,Complex.mul_re,Complex.sub_im,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat]
  ring

theorem flatJ_exp_bound (l σ : ℝ) (w : ℂ) (s : ℝ) :
    ‖Complex.exp ((2:ℂ) * l * (w - s) - (σ:ℂ)^2 * (w - s)^2)‖ ≤
      exp (2*l*w.re + σ^2*w.im^2) * exp (-(2*l)*s) := by
  rw [flatJ_exp_norm,← exp_add,exp_le_exp]
  linarith only [mul_nonneg (sq_nonneg σ) (sq_nonneg (w.re-s))]

theorem flatJ_integrable (hl : 0 < l) (σ : ℝ) (w : ℂ) :
    IntegrableOn (fun s : ℝ => Complex.exp ((2:ℂ) * l * (w - s) - (σ:ℂ)^2 * (w - s)^2))
      (Ioi 0) := by
  have h := integrableOn_exp_mul_Ioi (show -(2*l) < 0 by linarith) 0
  exact (h.const_mul (exp (2*l*w.re + σ^2*w.im^2))).mono' (by fun_prop)
    (ae_of_all _ (flatJ_exp_bound l σ w))

theorem continuous_flatJ (hl : 0 < l) :
    Continuous (fun p : ℝ × ℂ => flatJ l p.1 p.2) := by
  let c := fun p : ℝ × ℂ => exp (2*l*p.2.re + p.1^2*p.2.im^2)
  have hc : Continuous c := by unfold c; fun_prop
  have hi := integrableOn_exp_mul_Ioi (show -(2*l) < 0 by linarith) 0
  refine continuous_iff_continuousAt.mpr fun p => ?_
  unfold flatJ
  refine continuousAt_of_dominated (Eventually.of_forall (by fun_prop)) ?_
    (hi.const_mul (c p + 1)) (ae_of_all _ (by fun_prop))
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_const
    (show c p < c p + 1 by linarith)] with q hq
  exact ae_of_all _ fun s => (flatJ_exp_bound l q.1 q.2 s).trans
    (mul_le_mul_of_nonneg_right hq.le (exp_pos _).le)

theorem flatJ_zero (hl : 0 < l) (w : ℂ) :
    flatJ l 0 w = Complex.exp (2*(l:ℂ)*w) / (2*(l:ℂ)) := by
  have hn : (-(2*(l:ℂ))).re < 0 := by simp; linarith
  have he (s : ℝ) : Complex.exp ((2:ℂ) * l * (w - s) - ((0:ℝ):ℂ)^2 * (w - s)^2) =
      Complex.exp (2*(l:ℂ)*w) * Complex.exp (-(2*(l:ℂ))*s) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold flatJ
  simp_rw [he]
  rw [integral_const_mul,integral_exp_mul_complex_Ioi hn]
  simp [div_eq_mul_inv]

theorem differentiable_flatJ (hl : 0 < l) (σ : ℝ) : Differentiable ℂ (flatJ l σ) := by
  intro w
  let E := fun (z : ℂ) (s : ℝ) =>
    Complex.exp ((2:ℂ) * l * (z - s) - (σ:ℂ)^2 * (z - s)^2)
  let D := fun z : ℂ => (2:ℂ)*l - (σ:ℂ)^2*2*z
  let D' := fun (z : ℂ) (s : ℝ) => E z s * (D z + (σ:ℂ)^2*2*s)
  let c := fun z : ℂ => exp (2*l*z.re + σ^2*z.im^2)
  let C := c w + 1
  let M := ‖D w‖ + 1
  have hc : Continuous c := by unfold c; fun_prop
  have hd : Continuous D := by unfold D; fun_prop
  have nh : {z | c z < C ∧ ‖D z‖ < M} ∈ 𝓝 w :=
    (hc.continuousAt.eventually_lt continuousAt_const (show c w < C by unfold C; linarith)).and
    (hd.norm.continuousAt.eventually_lt continuousAt_const
      (show ‖D w‖ < M by unfold M; linarith))
  have hi := integrableOn_exp_mul_Ioi (show -(2*l) < 0 by linarith) 0
  have hj : IntegrableOn (fun s : ℝ => s * exp (-(2*l)*s)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
      (show (-1:ℝ) < 1 by norm_num) (show (0:ℝ) < 1 by norm_num)
      (show 0 < 2*l by linarith)
  let B := fun s => C * (M * exp (-(2*l)*s) + (σ^2*2) * (s * exp (-(2*l)*s)))
  have hB : IntegrableOn B (Ioi 0) :=
    ((hi.const_mul M).add (hj.const_mul (σ^2*2))).const_mul C
  have hbound : ∀ᵐ s : ℝ ∂volume.restrict (Ioi 0), ∀ z ∈ {z | c z < C ∧ ‖D z‖ < M},
      ‖D' z s‖ ≤ B s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs z hz
    have hE : ‖E z s‖ ≤ C * exp (-(2*l)*s) :=
      (flatJ_exp_bound l σ z s).trans (mul_le_mul_of_nonneg_right hz.1.le (exp_pos _).le)
    have hD : ‖D z + (σ:ℂ)^2*2*s‖ ≤ M + σ^2*2*s := by
      apply (norm_add_le _ _).trans
      refine add_le_add hz.2.le ?_
      simp [abs_of_pos (show 0 < s from hs)]
    unfold D'
    rw [norm_mul]
    exact (mul_le_mul hE hD (norm_nonneg _) ((norm_nonneg _).trans hE)).trans_eq
      (by unfold B; ring)
  have hdiff (z : ℂ) (s : ℝ) : HasDerivAt (fun y => E y s) (D' z s) z := by
    have h := (hasDerivAt_id z).sub_const (s:ℂ)
    convert (((h.const_mul (2*(l:ℂ))).sub ((h.pow 2).const_mul ((σ:ℂ)^2))).cexp) using 1
    · rfl
    simp [D',D,E]
    ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := E) (F' := D') nh (Eventually.of_forall (by unfold E; fun_prop))
    (flatJ_integrable hl σ w) (by unfold D' E D; fun_prop) hbound hB
    (ae_of_all _ fun s z _ => hdiff z s)
  exact h.2.differentiableAt

/-- On the real line one can replace the half-line by the entire Gaussian. -/
theorem flatJ_real_bound (hσ : 0 < σ) (l : ℝ) (hw : w.im = 0) :
    ‖flatJ l σ w‖ ≤ exp (l^2/σ^2) * (√π/σ) := by
  let c := w.re - l/σ^2
  let g := fun s : ℝ => exp (-(σ^2)*s^2)
  have hg : Integrable g := integrable_exp_neg_mul_sq (by positivity)
  have he (s : ℝ) :
      ‖Complex.exp ((2:ℂ) * l * (w - s) - (σ:ℂ)^2 * (w - s)^2)‖ =
        exp (l^2/σ^2) * g (c-s) := by
    unfold c g
    rw [flatJ_exp_norm,hw,← exp_add]
    congr 1
    field_simp
    ring
  have hi := (hg.comp_sub_left c).const_mul (exp (l^2/σ^2))
  refine (norm_integral_le_of_norm_le (hi.integrableOn (s := Ioi 0))
    (ae_of_all _ fun s => (he s).le)).trans ?_
  apply (setIntegral_le_integral hi (ae_of_all _ fun s => by unfold g; positivity)).trans_eq
  rw [integral_const_mul,integral_sub_left_eq_self]
  unfold g
  rw [integral_gaussian,sqrt_div pi_pos.le,sqrt_sq hσ.le]

#print axioms flatJ_integrable
#print axioms continuous_flatJ
#print axioms flatJ_zero
#print axioms differentiable_flatJ
#print axioms flatJ_real_bound
end Wigner.Oval
