module
public import CarrierGaussianDef
public import CarrierBarrier
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

/-!
The Gaussian transform is entire for integrable data. The unit-circle
Cauchy estimate bounds its differentiated integrand uniformly on compact
sets by a constant times the input norm. A separate calculation keeps
the sharp prefactor in the growth estimate for bounded data.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Set Metric Filter Topology MeasureTheory Real

def gaussianFactor (L : ℝ) (z : ℂ) (y : ℝ) : ℂ :=
  Complex.exp (-(L:ℂ)*(((y:ℂ)-z)^2 - 2*Complex.I*((y:ℂ)-z)))

theorem norm_gaussianFactor (L : ℝ) (z : ℂ) (y : ℝ) :
    ‖gaussianFactor L z y‖ =
      exp (L * (z.im^2+2*z.im)) * exp (-L * (y-z.re)^2) := by
  rw [gaussianFactor,Complex.norm_exp,← Real.exp_add]
  congr 1
  simp only [sq,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
    Complex.I_im,Complex.re_ofNat,Complex.im_ofNat]
  ring

variable {h : ℝ → ℂ} {L B : ℝ}

theorem gaussianFactor_le (hL : 0 < L) (z : ℂ) (y : ℝ) :
    ‖gaussianFactor L z y‖ ≤ exp (L * (z.im^2+2*z.im)) := by
  rw [norm_gaussianFactor]
  exact mul_le_of_le_one_right (exp_pos _).le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL.le) (sq_nonneg _)))

theorem gaussian_integrable (hL : 0 < L) (hi : Integrable h) (z : ℂ) :
    Integrable (fun y => gaussianFactor L z y * h y) := by
  have hm : Continuous (gaussianFactor L z) := by unfold gaussianFactor; fun_prop
  apply (hi.norm.const_mul (exp (L * (z.im^2+2*z.im)))).mono'
    (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  filter_upwards with y
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (gaussianFactor_le hL z y) (norm_nonneg _)

private def gfDer (L : ℝ) (z : ℂ) (y : ℝ) : ℂ :=
  gaussianFactor L z y * (2*(L:ℂ)*((y:ℂ)-z-Complex.I))

private theorem gaussianFactor_der (L : ℝ) (z : ℂ) (y : ℝ) :
    HasDerivAt (fun w => gaussianFactor L w y) (gfDer L z y) z := by
  have hu := (hasDerivAt_id' z).const_sub (y:ℂ)
  have hd := (((hu.pow 2).sub (hu.const_mul (2*Complex.I))).const_mul (-(L:ℂ))).cexp
  convert hd using 1
  · rfl
  unfold gfDer gaussianFactor
  simp only [Pi.sub_apply,Pi.pow_apply]
  ring

private theorem gaussianFactor_der_bound (hL : 0 < L) {z w : ℂ}
    (hw : w ∈ ball z 1) (y : ℝ) :
    ‖gfDer L w y‖ ≤ exp (L * ((‖z‖+2)^2 + 2*(‖z‖+2))) := by
  have hd : Differentiable ℂ (fun u => gaussianFactor L u y) :=
    fun u => (gaussianFactor_der L u y).differentiableAt
  rw [← (gaussianFactor_der L w y).deriv]
  have hh (u : ℂ) (hu : u ∈ sphere w 1) :
      ‖gaussianFactor L u y‖ ≤ exp (L * ((‖z‖+2)^2 + 2*(‖z‖+2))) := by
    have h1 : dist u w = 1 := hu
    have h2 : dist w z < 1 := hw
    have hn : ‖u‖ ≤ ‖z‖+2 := by
      have hh := dist_triangle u z 0
      simp only [dist_zero_right] at hh
      linarith only [hh,dist_triangle u w z,h1,h2]
    have him := (Complex.abs_im_le_norm u).trans hn
    have hs := pow_le_pow_left₀ (abs_nonneg u.im) him 2
    rw [sq_abs] at hs
    apply (gaussianFactor_le hL u y).trans
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by linarith only [hs,(abs_le.mp him).2]) hL.le)
  simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (show (0:ℝ) < 1 by norm_num) hd.diffContOnCl hh

theorem gaussianH_differentiable (hL : 0 < L) (hi : Integrable h) :
    Differentiable ℂ (gaussianH h L) := by
  let F := fun (z : ℂ) (y : ℝ) => gaussianFactor L z y * h y
  let F' := fun (z : ℂ) (y : ℝ) => gfDer L z y * h y
  intro z
  have hm : AEStronglyMeasurable (F' z) volume := by
    have hc : Continuous (gfDer L z) := by unfold gfDer gaussianFactor;fun_prop
    exact hc.aestronglyMeasurable.mul hi.aestronglyMeasurable
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=F') (μ:=volume) (ball_mem_nhds z (show (0:ℝ) < 1 by norm_num))
    (Eventually.of_forall fun w => (gaussian_integrable hL hi w).aestronglyMeasurable)
    (gaussian_integrable hL hi z) hm
    (bound:=fun y => exp (L*((‖z‖+2)^2 + 2*(‖z‖+2)))*‖h y‖)
    (Eventually.of_forall fun y w hw => by
      unfold F'
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (gaussianFactor_der_bound hL hw y) (norm_nonneg _))
    (hi.norm.const_mul _)
    (Eventually.of_forall fun y w _ => (gaussianFactor_der L w y).mul_const (h y))
  exact (he.2.const_mul ((√(L/π):ℝ):ℂ)).differentiableAt

#print axioms gaussianH_differentiable


private def majorant (L B : ℝ) (z : ℂ) (y : ℝ) :=
  (B * exp (L * (z.im^2 + 2*z.im))) * exp (-L*(y-z.re)^2)

private theorem majorant_integrable (hL : 0 < L) (B : ℝ) (z : ℂ) :
    Integrable (majorant L B z) :=
  ((integrable_exp_neg_mul_sq hL).comp_sub_right z.re).const_mul _

private theorem majorant_bound (hb : ∀ y, ‖h y‖ ≤ B) (L : ℝ) (z : ℂ) (y : ℝ) :
    ‖gaussianFactor L z y * h y‖ ≤ majorant L B z y := by
  rw [norm_mul,norm_gaussianFactor,mul_comm]
  unfold majorant
  rw [mul_assoc B]
  exact mul_le_mul_of_nonneg_right (hb y) (by positivity)

/-- No support condition is needed for the global Gaussian estimate. -/
theorem gaussian_bounded_integrable (hL : 0 < L) (hm : AEStronglyMeasurable h volume) (hb : ∀ y, ‖h y‖ ≤ B)
    (z : ℂ) : Integrable (fun y => gaussianFactor L z y * h y) := by
  have hc : Continuous (gaussianFactor L z) := by unfold gaussianFactor; fun_prop
  exact (majorant_integrable hL B z).mono' (hc.aestronglyMeasurable.mul hm)
    (Eventually.of_forall (majorant_bound hb L z))

theorem gaussianH_bound_ae (hL : 0 < L) (hm : AEStronglyMeasurable h volume) (hb : ∀ y, ‖h y‖ ≤ B)
    (z : ℂ) : ‖gaussianH h L z‖ ≤ B * exp (L*(z.im^2 + 2*z.im)) := by
  have hi := gaussian_bounded_integrable hL hm hb z
  have hbound := (norm_integral_le_integral_norm (fun y => gaussianFactor L z y * h y)).trans
    (integral_mono hi.norm (majorant_integrable hL B z) (majorant_bound hb L z))
  have hn : (∫ y : ℝ, majorant L B z y) =
      (B * exp (L * (z.im^2 + 2*z.im))) * √(π/L) := by
    unfold majorant
    rw [integral_const_mul,integral_sub_right_eq_self (fun x : ℝ => exp (-L*x^2)) z.re,
      integral_gaussian]
  have hs : √(L/π) * √(π/L) = 1 := by
    rw [←sqrt_mul (by positivity),show L/π*(π/L)=1 by field_simp,sqrt_one]
  rw [gaussianH,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hbound (sqrt_nonneg _)).trans_eq ?_
  rw [hn,mul_left_comm,hs,mul_one]

theorem gaussianH_bound (hL : 0 < L) (hm : Measurable h) (hb : ∀ y, ‖h y‖ ≤ B)
    (z : ℂ) : ‖gaussianH h L z‖ ≤ B * exp (L*(z.im^2 + 2*z.im)) :=
  gaussianH_bound_ae hL hm.aestronglyMeasurable hb z

theorem gaussianH_disk_gain {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < min 1 r ∧
      ∀ {h : ℝ → ℂ} {C L : ℝ}, 0 < C → 0 < L → Integrable h →
      (∀ y, ‖h y‖ ≤ C) →
      (∀ x : ℝ, |x| ≤ r → ‖gaussianH h L x‖ ≤ C * exp (-c*L)) →
      ∀ z : ℂ, ‖z‖ < ρ → ‖gaussianH h L z‖ ≤ C * exp (-(c/2)*L) := by
  obtain ⟨ρ,hρ,hρ',H⟩ := disk_gain hr hc
  refine ⟨ρ,hρ,hρ',?_⟩
  intro h C L hC hL hi hb hx
  exact H (gaussianH h L) C L hC hL (gaussianH_differentiable hL hi) hx
    (gaussianH_bound_ae hL hi.aestronglyMeasurable hb)

#print axioms gaussianH_bound
#print axioms gaussianH_disk_gain

end Wigner.NegativeCorrection

namespace Wigner.NegativeCorrection
open Real MeasureTheory Filter

/-- The radius is independent of the center and of the constants in the
eventual real-axis estimate. The larger of the two prefactors suffices. -/
theorem gaussianH_eventual_disk {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < min 1 r ∧
      ∀ {h : ℝ → ℂ} {B C x₀ : ℝ}, 0 < C → Integrable h → (∀ y, ‖h y‖ ≤ B) →
      (∀ᶠ L : ℝ in atTop, ∀ x : ℝ, |x-x₀| ≤ r → ‖gaussianH h L x‖ ≤ C*exp (-c*L)) →
      ∀ᶠ L : ℝ in atTop, ∀ z : ℂ, ‖z-(x₀:ℂ)‖ < ρ →
        ‖gaussianH h L z‖ ≤ max B C * exp (-(c/2)*L) := by
  obtain ⟨ρ,hρ,hρ',H⟩ := disk_gain hr hc
  refine ⟨ρ,hρ,hρ',?_⟩
  intro h B C x₀ hC hi hb hreal
  filter_upwards [eventually_gt_atTop 0,hreal] with L hL hbase
  let F := fun z : ℂ => gaussianH h L (z + (x₀:ℂ))
  have hd : Differentiable ℂ F :=
    (gaussianH_differentiable hL hi).comp (differentiable_id.add_const _)
  have htrace (x : ℝ) (hx : |x| ≤ r) : ‖F x‖ ≤ max B C * exp (-c*L) := by
    have h' := hbase (x+x₀) (by simpa using hx)
    rw [Complex.ofReal_add] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
  have hall (z : ℂ) : ‖F z‖ ≤ max B C * exp (L*(z.im^2+2*z.im)) := by
    have h' := gaussianH_bound_ae hL hi.aestronglyMeasurable hb (z+(x₀:ℂ))
    rw [Complex.add_im,Complex.ofReal_im,add_zero] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  intro z hz
  have he := H F (max B C) L (hC.trans_le (le_max_right _ _)) hL hd htrace hall _ hz
  simpa only [F,sub_add_cancel] using he

#print axioms gaussianH_eventual_disk

end Wigner.NegativeCorrection
