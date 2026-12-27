module
public import OpposingSmallFourier
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section

/-! Gradient separation for the Cartesian phase in §6.9.
The gradient is divided by 2π as in the Fourier transform on L². -/
noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Filter FourierTransform Real Topology LineDeriv Set Metric
open scoped SchwartzMap RealInnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι : Type*} [Fintype ι] {z a c γ L r R s : ℝ}

def phase (z a c γ : ℝ) (y x : V) :=
  z - a*‖x‖^2 - c*‖y‖^2 + γ*⟪x,y⟫

def grad (a γ : ℝ) (y x : V) :=
  (2*π)⁻¹ • ((-2*a) • x + γ • y)

def coeff (ι : Type*) (a : ℝ) : ι × ι → ℝ :=
  by classical exact fun i => if i.1 = i.2 then -a else 0

omit [Fintype ι] in
theorem coeff_le {A : ℝ} (ha : |a| ≤ A) (i : ι × ι) : |coeff ι a i| ≤ A := by
  unfold coeff
  split
  · rwa [abs_neg]
  · rw [abs_zero]
    exact (abs_nonneg _).trans ha

theorem quad_coeff (b : OrthonormalBasis ι ℝ V) (a : ℝ) (w : V) :
    quad b (coeff ι a) w = -a*‖w‖^2 := by
  classical
  rw [quad, Fintype.sum_prod_type, ← b.sum_sq_norm_inner_left, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [coeff,ite_mul,Real.norm_eq_abs,sq,mul_assoc]

theorem phase_quad (b : OrthonormalBasis ι ℝ V) (z a c γ : ℝ) (y : V) :
    quadraticPhase (phase z a c γ y) (grad a γ y) (quad b (coeff ι a)) := by
  intro x w t
  have hp : 2*π ≠ 0 := by positivity
  rw [quad_coeff]
  simp only [phase,grad,norm_add_sq_real,inner_add_left,inner_add_right,
    real_inner_smul_left,inner_smul_right,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,real_inner_comm x w]
  rw [← mul_assoc (2*π),mul_inv_cancel₀ hp,one_mul]
  ring

theorem grad_continuous (a γ : ℝ) (y : V) : Continuous (grad a γ y) := by
  unfold grad
  fun_prop

theorem grad_lt {x y : V} (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ R)
    (h : 2*|a| *s + |γ| *R < π*r) : ‖grad a γ y x‖ < r/2 := by
  rw [grad,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_lt_iff₀ (by positivity)]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos
    (by norm_num : (0:ℝ)<2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx (by positivity))
    (mul_le_mul_of_nonneg_left hy (by positivity))).trans_lt (h.trans_eq (by ring))

def bump (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hr : 0 < r) : ContDiffBump (0 : V) :=
  ⟨r/2,r,by linarith,by linarith⟩

variable [FiniteDimensional ℝ V]

def low (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hr : 0 < r) : 𝓢(V,ℂ) :=
  let f := bump V hr
  let h : HasCompactSupport (Complex.ofRealCLM ∘ f) := f.hasCompactSupport.comp_left rfl
  h.toSchwartzMap (Complex.ofRealCLM.contDiff.comp f.contDiff)

theorem low_out (hr : 0 < r) (ξ : V) (h : r ≤ ‖ξ‖) : low V hr ξ = 0 := by
  change ((bump V hr ξ:ℝ):ℂ) = 0
  rw [(bump V hr).zero_of_le_dist (by rw [dist_zero_right];exact h),Complex.ofReal_zero]

theorem low_flat (hr : 0 < r) {H : 𝓢(V,ℂ)} {y : V}
    (hx : ∀ x ∈ tsupport (H : V → ℂ), ‖x‖ ≤ s) (hy : ‖y‖ ≤ R)
    (h : 2*|a| *s + |γ| *R < π*r) : flatOn (grad a γ y) (low V hr) H 1 := by
  intro x hs
  have hm : grad a γ y x ∈ ball 0 (r/2) := by
    rw [mem_ball,dist_zero_right]
    exact grad_lt (hx _ hs) hy h
  filter_upwards [isOpen_ball.mem_nhds hm] with ξ hξ
  change ((bump V hr ξ:ℝ):ℂ) = 1
  rw [(bump V hr).one_of_mem_closedBall (ball_subset_closedBall hξ),Complex.ofReal_one]

#print axioms phase_quad
#print axioms low_flat
end Flandrin.OpposingCutoff.Small
