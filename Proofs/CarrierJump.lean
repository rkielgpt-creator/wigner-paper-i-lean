module
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-!
# Boundary jump for the Cauchy integral on a line

Paper I, Lemma 3.3. The sign of the kernel is y minus z. Subtracting
the lower branch from the upper branch and scaling about x gives the
mass density 1/(1+t²), with integral π.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Filter Topology MeasureTheory
open scoped Real

def cauchyH (h : ℝ → ℂ) (z : ℂ) := ∫ y : ℝ, h y / ((y:ℂ)-z)

private theorem cauchy_distance (y : ℝ) (z : ℂ) : |z.im| ≤ ‖(y:ℂ)-z‖ := by
  simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] using
    Complex.abs_im_le_norm ((y:ℂ)-z)

theorem cauchyH_integrable {h : ℝ → ℂ} (hi : Integrable h) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun y : ℝ => h y / ((y:ℂ)-z)) := by
  refine (hi.norm.div_const |z.im|).mono'
    ((hi.aemeasurable.div (by fun_prop)).aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (abs_pos.mpr hz) (cauchy_distance _ _)

theorem cauchyH_holo {h : ℝ → ℂ} (hi : Integrable h) {z : ℂ} (hz : z.im ≠ 0) :
    DifferentiableAt ℂ (cauchyH h) z := by
  let r := |z.im| / 2
  have hr : 0 < r := half_pos (abs_pos.mpr hz)
  have hs : {w : ℂ | r < |w.im|} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_im.abs).mem_nhds
      (half_lt_self (abs_pos.mpr hz))
  let F (w : ℂ) (y : ℝ) := h y / ((y:ℂ)-w)
  let G (w : ℂ) (y : ℝ) := h y / ((y:ℂ)-w)^2
  have hf (w) : AEStronglyMeasurable (F w) volume :=
    (hi.aemeasurable.div (by fun_prop)).aestronglyMeasurable
  have hg : AEStronglyMeasurable (G z) volume :=
    (hi.aemeasurable.div (by fun_prop)).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    hs (Eventually.of_forall hf) (cauchyH_integrable hi hz) hg ?_
    (hi.norm.div_const (r^2)) ?_).2.differentiableAt
  · filter_upwards with y w hw
    have he : r ≤ ‖(y:ℂ)-w‖ := (show r < |w.im| from hw).le.trans (cauchy_distance y w)
    unfold G
    rw [norm_div, norm_pow]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (pow_le_pow_left₀ hr.le he _)
  · filter_upwards with y w hw
    have he : (y:ℂ) - w ≠ 0 := norm_pos_iff.mp
      ((hr.trans (show r < |w.im| from hw)).trans_le (cauchy_distance y w))
    simpa only [F, G, zero_mul, mul_neg, mul_one, sub_neg_eq_add, zero_add] using!
      (hasDerivAt_const w (h y)).div ((hasDerivAt_id' w).const_sub (y : ℂ)) he

#print axioms cauchyH_integrable
#print axioms cauchyH_holo

private theorem cauchy_scaled_identity {v : ℝ} (hv : 0 < v)
    (x t : ℝ) (a : ℂ) :
    (v : ℂ) * (a / (↑(x+v*t) - ((x:ℂ) + ↑v*Complex.I)) -
        a / (↑(x+v*t) - ((x:ℂ) - ↑v*Complex.I))) =
      2 * Complex.I * ((1+t^2)⁻¹ • a) := by
  let u := (↑(x+v*t) : ℂ) - ((x:ℂ) + ↑v*Complex.I)
  let w := (↑(x+v*t) : ℂ) - ((x:ℂ) - ↑v*Complex.I)
  have huw : u * w = (v:ℂ)^2 * ↑(1+t^2 : ℝ) := by
    unfold u w
    push_cast
    rw [show (↑x + ↑v*↑t - (↑x + ↑v*Complex.I)) =
      (↑v*↑t - ↑v*Complex.I : ℂ) by ring,
      show (↑x + ↑v*↑t - (↑x - ↑v*Complex.I)) =
      (↑v*↑t + ↑v*Complex.I : ℂ) by ring,
      mul_comm (_ - _) (_ + _), ← sq_sub_sq, mul_pow, mul_pow, Complex.I_sq]
    ring
  have hv' : (v:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have ht' : (↑(1+t^2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hn : u * w ≠ 0 := by rw [huw]; exact mul_ne_zero (pow_ne_zero _ hv') ht'
  have hw : w - u = 2 * (v:ℂ) * Complex.I := by unfold u w; ring
  change (v : ℂ) * (a / u - a / w) = _
  rw [div_sub_div a a (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn), huw,
    mul_comm u a, ← mul_sub, hw, Complex.real_smul, Complex.ofReal_inv]
  field_simp

theorem cauchyH_jump_formula {h : ℝ → ℂ} (hi : Integrable h)
    (x : ℝ) {v : ℝ} (hv : 0 < v) :
    cauchyH h ((x:ℂ) + (v:ℂ)*Complex.I) - cauchyH h ((x:ℂ) - (v:ℂ)*Complex.I) =
    2 * Complex.I * ∫ t : ℝ, (1+t^2)⁻¹ • h (x+v*t) := by
  let z₁ := (x:ℂ) + (v:ℂ)*Complex.I
  let z₂ := (x:ℂ) - (v:ℂ)*Complex.I
  have h₁ : z₁.im ≠ 0 := by simp [z₁, hv.ne']
  have h₂ : z₂.im ≠ 0 := by simp [z₂, hv.ne']
  let D (y : ℝ) := h y / ((y:ℂ)-z₁) - h y / ((y:ℂ)-z₂)
  have hs : (v:ℂ) * (∫ t : ℝ, D (x+v*t)) = ∫ y : ℝ, D y := by
    rw [Measure.integral_comp_mul_left (fun y => D (x+y)) v,
      integral_add_left_eq_self D x, abs_of_pos (inv_pos.mpr hv), Complex.real_smul,
      Complex.ofReal_inv, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hv.ne')]
  rw [cauchyH, cauchyH, ← integral_sub (cauchyH_integrable hi h₁) (cauchyH_integrable hi h₂)]
  change (∫ y : ℝ, D y) = _
  rw [← hs, ← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun t => cauchy_scaled_identity hv x t (h (x+v*t)))

#print axioms cauchyH_jump_formula

/-- The rescaled Cauchy kernel has total mass π, independent of v. -/
theorem tendsto_cauchy_rescaled {h : ℝ → ℂ} {x B : ℝ}
    (hm : Measurable h) (hb : ∀ y, ‖h y‖ ≤ B) (hx : ContinuousAt h x) :
    Tendsto (fun v : ℝ => ∫ t : ℝ, (1+t^2)⁻¹ • h (x+v*t))
      (𝓝[>] 0) (𝓝 ((π:ℂ)*h x)) := by
  have ht : Tendsto (fun v : ℝ => ∫ t : ℝ, (1+t^2)⁻¹ • h (x+v*t))
      (𝓝[>] 0) (𝓝 (∫ t : ℝ, (1+t^2)⁻¹ • h x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => (1+t^2)⁻¹*B)
      ?_ ?_ (integrable_inv_one_add_sq.mul_const B) ?_
    · refine Eventually.of_forall fun v => Measurable.aestronglyMeasurable ?_
      exact (show Measurable (fun t : ℝ => (1+t^2)⁻¹) by fun_prop).smul
        (hm.comp (show Measurable (fun t : ℝ => x+v*t) by fun_prop))
    · refine Eventually.of_forall fun v => ae_of_all _ fun t => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (hb _) (by positivity)
    · refine ae_of_all _ fun t => ?_
      have hv : Tendsto (fun v : ℝ => x+v*t) (𝓝[>] 0) (𝓝 x) := by
        simpa using (((tendsto_id (x := 𝓝 (0 : ℝ))).mul_const t).const_add x).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0))
      exact tendsto_const_nhds.smul (hx.tendsto.comp hv)
  rw [integral_smul_const, integral_univ_inv_one_add_sq, Complex.real_smul] at ht
  exact ht

/-- The jump is upper minus lower for the denominator y - z. -/
theorem cauchy_jump {h : ℝ → ℂ} {x B : ℝ} (hm : Measurable h)
    (hb : ∀ y, ‖h y‖ ≤ B) (hi : Integrable h) (hx : ContinuousAt h x) :
    Tendsto (fun v : ℝ => (cauchyH h ((x:ℂ)+(v:ℂ)*Complex.I) -
      cauchyH h ((x:ℂ)-(v:ℂ)*Complex.I)) / (2 * Real.pi * Complex.I))
      (𝓝[>] 0) (𝓝 (h x)) := by
  have ht := ((tendsto_cauchy_rescaled hm hb hx).const_mul (2*Complex.I)).div_const
    (2 * (π:ℂ) * Complex.I)
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hn : 2 * (π:ℂ) * Complex.I ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hp)
    Complex.I_ne_zero
  rw [div_eq_iff hn |>.mpr (show 2*Complex.I*((π:ℂ)*h x) = h x * (2*π*Complex.I) by ring)] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  rw [cauchyH_jump_formula hi x (show 0 < v from hv)]

#print axioms tendsto_cauchy_rescaled
#print axioms cauchy_jump
end Wigner.NegativeCorrection
