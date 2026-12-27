module
public import CompareAxes

@[expose] public section

/-! Differentiating the actual relative logarithm on the vertical
axis shows that its mixed derivative at the origin vanishes. -/
noncomputable section
namespace Flandrin.Graph
open Filter NormedSpace Wigner.SupplementPV
open scoped Topology Matrix.Norms.Operator
variable {d : ℕ}

theorem quotient_deriv {f g : ℝ → Mat d} {a b X : Mat d}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0)
    (hz : f 0 = X) (hw : g 0 = X) (hu : IsUnit X) :
    HasDerivAt (fun t => localLog ((f t)⁻¹ * g t)) (X⁻¹ * (b-a)) 0 := by
  have he := X.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hi := inv_deriv hf (by rw [hz];exact hu)
  have hh := hi.mul hg
  rw [hz,hw,Matrix.neg_mul,Matrix.mul_assoc _ X⁻¹,he,Matrix.mul_one,
    neg_add_eq_sub,←Matrix.mul_sub] at hh
  exact localLog_deriv hh (by rw [hz,hw,he])

def firstDifference (P Q : Mat d) (y : ℝ) :=
  axisResolvent Q y * firstC P * axisResolvent Q y -
    halfCayley Q y * firstC P * halfCayley Q y

theorem firstDifference_zero (P Q : Mat d) : firstDifference P Q 0 = 0 := by
  rw [firstDifference,axisResolvent_zero,halfCayley_zero,sub_self]

theorem firstDifference_deriv (P Q : Mat d) : HasDerivAt (firstDifference P Q) 0 0 := by
  have hs := axisResolvent_deriv Q
  have hh := halfCayley_deriv Q
  have h := (((hs.mul_const (firstC P)).mul hs).sub ((hh.mul_const (firstC P)).mul hh))
  simp only [axisResolvent_zero,halfCayley_zero,sub_self] at h
  exact h

theorem relativeLog_dx (P Q : Mat d) :
    ∀ᶠ y in 𝓝 (0:ℝ), HasDerivAt (fun x => relativeLog P Q x y)
      ((coeffC Q Q y 0)⁻¹ * firstDifference P Q y) 0 := by
  filter_upwards [coeffC_axis_deriv P Q,comparisonC_axis P Q,coeffC_axis_unit Q Q]
    with y hy hh hu
  exact quotient_deriv (comparisonC_axis_deriv P Q y) hy hh (coeffC_axis P Q y) hu

theorem relativeLog_mixed (P Q : Mat d) :
    deriv (fun y => deriv (fun x => relativeLog P Q x y) 0) 0 = 0 := by
  have hc := inv_deriv (coeffC_jet Q Q).first
    (show IsUnit (coeffC Q Q 0 0) by rw [coeffC_zero];exact isUnit_one)
  have h := hc.mul (firstDifference_deriv P Q)
  simp only [firstDifference_zero,Matrix.mul_zero,add_zero] at h
  apply HasDerivAt.deriv
  apply h.congr_of_eventuallyEq
  filter_upwards [relativeLog_dx P Q] with y hy using hy.deriv

#print axioms relativeLog_dx
#print axioms relativeLog_mixed
end Flandrin.Graph
