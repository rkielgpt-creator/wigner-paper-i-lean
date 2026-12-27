module
public import CompareSmooth

@[expose] public section

/-! Exact agreement on the two axes and the derivative in the first
variable along the second axis. -/
noncomputable section
namespace Flandrin.Graph
open Filter NormedSpace Wigner.SupplementPV
open scoped Topology Matrix.Norms.Operator
variable {d : ℕ}

def axisResolvent (Q : Mat d) (y : ℝ) :=
  ((1:Mat d)+y • (-(paperJ d * Q)))⁻¹

theorem axisResolvent_zero (Q : Mat d) : axisResolvent Q 0 = 1 :=
  (AxisJet.inv_linear (paperJ d * Q)).value

theorem axisResolvent_deriv (Q : Mat d) : HasDerivAt (axisResolvent Q) (paperJ d * Q) 0 :=
  (AxisJet.inv_linear (paperJ d * Q)).first

theorem coeffC_axis (P Q : Mat d) (y : ℝ) : coeffC P Q 0 y = coeffC Q Q y 0 := by
  simp [coeffC,mix]

theorem coeffC_axis_unit (P Q : Mat d) :
    ∀ᶠ y in 𝓝 (0 : ℝ), IsUnit (coeffC P Q y 0) :=
  (coeffC_jet P Q).first.continuousAt.eventually
    (Units.isOpen.eventually_mem (show IsUnit (coeffC P Q 0 0) by
      rw [coeffC_zero];exact isUnit_one))

theorem comparisonC_axis (P Q : Mat d) :
    ∀ᶠ y in 𝓝 (0 : ℝ), comparisonC P Q 0 y = coeffC Q Q y 0 := by
  filter_upwards [halfCayley_square Q] with y hy
  rw [comparisonC,coeffC_zero,Matrix.mul_one,hy]

theorem relativeLog_axis (P Q : Mat d) :
    ∀ᶠ y in 𝓝 (0 : ℝ), relativeLog P Q y 0 = 0 ∧ relativeLog P Q 0 y = 0 := by
  filter_upwards [comparisonC_axis P Q,coeffC_axis_unit P Q,coeffC_axis_unit Q Q]
    with y he h₁ h₂
  have hu {X : Mat d} (h : IsUnit X) : localLog (X⁻¹ * X) = 0 := by
    rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h),localLog_one]
  constructor
  · rw [relativeLog,relativeC,comparisonC,halfCayley_zero,Matrix.one_mul,Matrix.mul_one]
    exact hu h₁
  · rw [relativeLog,relativeC,he,coeffC_axis]
    exact hu h₂

theorem coeffC_axis_deriv (P Q : Mat d) :
    ∀ᶠ y in 𝓝 (0 : ℝ), HasDerivAt (fun x => coeffC P Q x y)
      (axisResolvent Q y * firstC P * axisResolvent Q y) 0 := by
  have hu : ∀ᶠ y in 𝓝 (0 : ℝ), IsUnit ((1:Mat d) + y • (-(paperJ d * Q))) :=
    (AxisJet.linear 1 (-(paperJ d * Q))).first.continuousAt.eventually
      (Units.isOpen.eventually_mem (show IsUnit ((1:Mat d) + (0:ℝ) • (-(paperJ d * Q))) by
        simp))
  filter_upwards [hu] with y hy
  let A := fun x : ℝ => y • (paperJ d * Q) + x • (paperJ d * P)
  have hh : HasDerivAt A (paperJ d * P) 0 := (AxisJet.linear _ _).first
  have he : 1 - A 0 = (1:Mat d) + y • (-(paperJ d * Q)) := by
    simp [A,sub_eq_add_neg]
  have hc := cayley_hasDerivAt_dot A 0 _ hh (by rw [he];exact hy)
  have ha : (fun x => coeffC P Q x y) = fun x =>
      Ring.inverse (1-A x) * (1+A x) := by
    funext x
    unfold coeffC cayley mix A
    rw [Matrix.nonsing_inv_eq_ringInverse,Matrix.mul_add (paperJ d),Matrix.mul_smul,Matrix.mul_smul,
      add_comm (x • (paperJ d * P))]
  rw [ha,firstC,Matrix.mul_add,Matrix.add_mul,axisResolvent,
    Matrix.nonsing_inv_eq_ringInverse,←he]
  exact hc

theorem comparisonC_axis_deriv (P Q : Mat d) (y : ℝ) :
    HasDerivAt (fun x => comparisonC P Q x y)
      (halfCayley Q y * firstC P * halfCayley Q y) 0 :=
  ((coeffC_jet P Q).first.const_mul _).mul_const _

#print axioms relativeLog_axis
#print axioms coeffC_axis_deriv
end Flandrin.Graph
