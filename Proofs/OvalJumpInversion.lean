module
public import OvalBoundaryQuotient
public import Mathlib.Analysis.Complex.SqrtDeriv

@[expose] public section

/-! From a small holomorphic jump on a radial shell to the upper strip.
The jump needs only a continuous boundary trace and a bound on the frontier. -/
noncomputable section
namespace Wigner.Oval.BoundaryQuotient
open Set Filter Topology Complex

variable {q r : ℂ → ℝ} {R η b : ℝ} {J : ℂ → ℂ} {w u z : ℂ}

/-- Principal square root in the normalized squared-radius variable. -/
def root (z : ℂ) := Complex.sqrt (1 + z)

/-- The angular map in the normalized jump coordinate. -/
def angular (J : ℂ → ℂ) (w : ℂ) := w * (exp (J w) / root (J w))

private theorem root_sq (z : ℂ) : root z ^ 2 = 1 + z := by
  rw [root, Complex.sqrt, ← Complex.cpow_mul_nat]
  norm_num

private theorem root_slit (hz : ‖z‖ ≤ 1/4) : 1 + z ∈ slitPlane := by
  left
  rw [add_re,one_re]
  linarith [(abs_le.mp (abs_re_le_norm z)).1]

/-- Rationalizing gives a unit Lipschitz constant around the value one. -/
theorem root_close (z : ℂ) : ‖root z - 1‖ ≤ ‖z‖ := by
  have h : 1 ≤ ‖root z + 1‖ := by
    apply le_trans _ (re_le_norm _)
    rw [add_re, one_re, root, Complex.sqrt, Complex.cpow_inv_two_re]
    exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  calc
    _ ≤ ‖root z - 1‖ * ‖root z + 1‖ := le_mul_of_one_le_right (norm_nonneg _) h
    _ = ‖z‖ := by rw [← norm_mul, (show (root z - 1) * (root z + 1) = z by
          rw [mul_comm, ← sq_sub_sq,root_sq]
          ring)]

private theorem root_lower (hz : ‖z‖ ≤ 1/4) : 3/4 ≤ ‖root z‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (root z)
  rw [norm_one, norm_sub_rev] at h
  linarith [root_close z]

private theorem root_ne (hz : ‖z‖ ≤ 1/4) : root z ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (root_lower hz))

/-- The jump contributes at most four times its size to the angular error. -/
theorem angular_error (hw : ‖w‖ ≤ 1) (hz : ‖J w‖ ≤ 1/4) :
    ‖angular J w - w‖ ≤ 4 * ‖J w‖ := by
  let z := J w
  have h := norm_sub_le (exp z - 1) (root z - 1)
  rw [sub_sub_sub_cancel_right] at h
  have hn : ‖exp z - root z‖ ≤ 3 * ‖z‖ := by
    linarith [Complex.norm_exp_sub_one_le (x := z) (hz.trans (by norm_num)),root_close z]
  rw [angular, ← mul_sub_one, div_sub_one (root_ne hz), norm_mul, norm_div]
  apply (mul_le_of_le_one_left (by positivity) hw).trans
  apply (div_le_iff₀ (norm_pos_iff.mpr (root_ne hz))).mpr
  exact hn.trans (by nlinarith [mul_le_mul_of_nonneg_left (root_lower hz) (norm_nonneg z)])

open scoped ComplexOrder in
private theorem root_trace {x : ℝ} (hx : 0 < x) : root ((x : ℂ)^2 - 1) = x := by
  rw [root, add_sub_cancel, ← ofReal_pow, Complex.sqrt_of_nonneg, ofReal_re, Real.sqrt_sq hx.le]
  exact ⟨sq_nonneg x,rfl⟩

private theorem angular_trace {x : ℝ} (hx : 0 < x)
    (ht : J ((x * Real.exp (1 - x ^ 2)) • u) = (x : ℂ) ^ 2 - 1) :
    angular J ((x * Real.exp (1 - x ^ 2)) • u) = u := by
  rw [angular,ht,root_trace hx,real_smul,ofReal_mul,ofReal_exp,ofReal_sub,
    ofReal_one,ofReal_pow,← neg_sub ((x : ℂ) ^ 2),exp_neg]
  have hne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hn := exp_ne_zero ((x : ℂ)^2 - 1)
  field_simp

/-- Data for the normalized jump. The input radius is a function of unit
vectors and the boundary values are its square minus one. -/
structure JumpData (q r : ℂ → ℝ) (R η b : ℝ) (J : ℂ → ℂ) : Prop where
  pos : 0 < R
  nonneg : 0 ≤ η
  small : η ≤ 1/4
  gap : R + 12 * η < Real.exp (-b)
  continuous : ContinuousOn q {u | ‖u‖ = 1}
  range : ∀ u, ‖u‖ = 1 → 1/2 < q u ∧ q u ≤ 1 ∧ Real.exp (-b) < q u
  radius : ∀ u, ‖u‖ = 1 → 0 < r u ∧ q u = r u * Real.exp (1 - r u ^ 2)
  regular : DiffContOnCl ℂ J (shell q R)
  trace : ∀ u, ‖u‖ = 1 → J (q u • u) = (r u : ℂ)^2 - 1
  bound : ∀ w ∈ frontier (shell q R), ‖J w‖ ≤ η

namespace JumpData
variable (H : JumpData q r R η b J)
include H

private theorem shell_sub : shell q R ⊆ Metric.closedBall 0 1 := by
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hw.2.le.trans (H.range _ (NormedSpace.norm_normalize
    (norm_pos_iff.mp (H.pos.trans hw.1)))).2.1

theorem jump_le (hw : w ∈ closure (shell q R)) : ‖J w‖ ≤ η :=
  Complex.norm_le_of_forall_mem_frontier_norm_le
    (Metric.isBounded_closedBall.subset H.shell_sub) H.regular H.bound hw

private theorem quarter (hw : w ∈ closure (shell q R)) : ‖J w‖ ≤ 1/4 :=
  (H.jump_le hw).trans H.small

theorem root_regular : DiffContOnCl ℂ (root ∘ J) (shell q R) := by
  have hs := H.regular.const_add 1
  exact ⟨Complex.differentiableOn_sqrt.comp hs.differentiableOn
    (fun _ hw => root_slit (H.quarter (subset_closure hw))),
    Complex.continuousOn_sqrt.comp hs.continuousOn fun _ hw => root_slit (H.quarter hw)⟩

/-- The hypotheses of the two boundary quotient comparisons now hold for
the angular map with error budget exactly four times the jump bound. -/
theorem angular_data : Data q R (4 * η) (Real.exp (-b)) (angular J) := by
  refine ⟨H.pos, by linarith [H.nonneg], by linarith [H.gap], H.continuous, H.range, ?_, ?_, ?_⟩
  · have hs := H.root_regular
    have hn (w) (hw : w ∈ closure (shell q R)) : (root ∘ J) w ≠ 0 := root_ne (H.quarter hw)
    exact ⟨differentiableOn_id.mul (H.regular.differentiableOn.cexp.div
        hs.differentiableOn fun _ hw => hn _ (subset_closure hw)),
      continuousOn_id.mul (H.regular.continuousOn.cexp.div hs.continuousOn hn)⟩
  · intro u hu
    obtain ⟨hp,he⟩ := H.radius u hu
    rw [he]
    exact angular_trace hp (by rw [← he]; exact H.trace u hu)
  · intro w hw
    have hm := frontier_subset_closure hw
    have hw' := closure_minimal H.shell_sub Metric.isClosed_closedBall hm
    rw [Metric.mem_closedBall, dist_zero_right] at hw'
    exact (angular_error hw' (H.quarter hm)).trans
      (mul_le_mul_of_nonneg_left (H.bound w hw) (by norm_num))

/-- A periodic analytic radius on the upper strip, continuous up to both
edges. The error bound on the radius equals the jump bound. -/
theorem upper_strip :
    ∃ f : ℂ → ℂ,
      Function.Periodic f (2 * (Real.pi : ℂ)) ∧
      ContinuousOn f {z | 0 ≤ z.im ∧ z.im ≤ b} ∧
      AnalyticOnNhd ℂ f {z | 0 < z.im ∧ z.im < b} ∧
      (∀ x : ℝ, f x = ↑(r (exp (x * I)))) ∧
      ∀ z : ℂ, 0 ≤ z.im → z.im ≤ b → ‖f z - 1‖ ≤ η := by
  let A : ℂ → ℂ := fun z => exp (z * I)
  let g := inverse q R (angular J)
  have HA : Differentiable ℂ A := by unfold A; fun_prop
  have h := H.angular_data
  have hm (z : ℂ) (hz : 0 ≤ z.im) (hz' : z.im ≤ b) :
      Real.exp (-b) ≤ ‖A z‖ ∧ ‖A z‖ ≤ 1 := by
    rw [show ‖A z‖ = Real.exp (-z.im) by unfold A; rw [norm_exp,mul_I_re]]
    exact ⟨Real.exp_le_exp.mpr (neg_le_neg hz'), Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)⟩
  have hm' (z : ℂ) (hz : 0 < z.im) (hz' : z.im < b) :
      Real.exp (-b) < ‖A z‖ ∧ ‖A z‖ < 1 := by
    rw [show ‖A z‖ = Real.exp (-z.im) by unfold A; rw [norm_exp,mul_I_re]]
    exact ⟨Real.exp_lt_exp.mpr (neg_lt_neg hz'), Real.exp_lt_one_iff.mpr (neg_neg_of_pos hz)⟩
  refine ⟨((root ∘ J) ∘ g) ∘ A, Complex.exp_mul_I_periodic.comp _, ?_, ?_, ?_, ?_⟩
  · apply (H.root_regular.continuousOn.comp h.inverse_continuous
      (fun _ hy => (h.inverse_spec hy.1 hy.2).1)).comp HA.continuous.continuousOn
    exact fun _ hz => hm _ hz.1 hz.2
  · have ho : IsOpen {z : ℂ | 0 < z.im ∧ z.im < b} :=
      (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_im).inter
        (isOpen_lt continuous_im (continuous_const (y := b)))
    apply DifferentiableOn.analyticOnNhd _ ho
    apply (H.root_regular.differentiableOn.comp h.inverse_analytic.differentiableOn
      (fun _ hy => (h.inverse_regular hy.1.le hy.2).1)).comp HA.differentiableOn
    exact fun _ hz => hm' _ hz.1 hz.2
  · intro x
    have hu : ‖A x‖ = 1 := Complex.norm_exp_ofReal_mul_I x
    simp only [Function.comp_apply, g, h.inverse_trace hu, H.trace _ hu,
      root_trace (H.radius _ hu).1]
    rfl
  · intro z hz hz'
    obtain ⟨hl,hr⟩ := hm z hz hz'
    exact (root_close _).trans (H.jump_le (h.inverse_spec hl hr).1)

end JumpData

#print axioms root_close
#print axioms angular_error
#print axioms JumpData.jump_le
#print axioms JumpData.angular_data
#print axioms JumpData.upper_strip

end Wigner.Oval.BoundaryQuotient
