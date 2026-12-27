module
public import WignerSupplementCayleyDifferentialDot
public import WignerSupplementMixedAxisRemainderDot
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! Literal double-difference finite-dimensional group computation in
Supplement (5.3).  For C(x) analytic in the matrix Lie group, set
V_h(x)=C(x)⁻¹ C(x+h), W_{h,k}(x)=V_h(x)⁻¹ V_h(x+k).
The exact mixed coefficient is the x derivative of the body logarithmic
velocity, and its x derivative is B''(x).
The mixed-axis factorization is the actual signed double FTC, so no
division by h or k (and no missing axis convention) is used. -/

open MeasureTheory Set
open scoped Interval

noncomputable section
namespace Wigner.SupplementPV

section Group

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [HasSummableGeomSeries R]

theorem inverse_curve_hasDerivAt_dot (A : ℝ→R) (t : ℝ) (D : R)
    (hA : HasDerivAt A D t) (hU : IsUnit (A t)) :
    HasDerivAt (fun x => Ring.inverse (A x))
      (-(Ring.inverse (A t)*D*Ring.inverse (A t))) t := by
  obtain ⟨u,hu⟩ := hU
  have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq t hA hu
  convert h using 1
  · rfl
  rw [← hu,Ring.inverse_unit]
  rfl

def groupFirstShiftDot (A : ℝ→R) (x h : ℝ) : R :=
  Ring.inverse (A x) * A (x+h)

def groupSecondShiftDot (A : ℝ→R) (x h k : ℝ) : R :=
  Ring.inverse (groupFirstShiftDot A x h) * groupFirstShiftDot A (x+k) h

def groupBodyVelocityDot (A DA : ℝ→R) (x : ℝ) : R :=
  Ring.inverse (A x)*DA x

omit [NormedAlgebra ℝ R] [HasSummableGeomSeries R] in
theorem groupFirstShift_zero_dot (A : ℝ→R) (x : ℝ) (hU : IsUnit (A x)) :
    groupFirstShiftDot A x 0=1 := by
  unfold groupFirstShiftDot
  rw [add_zero,Ring.inverse_mul_cancel _ hU]

omit [NormedAlgebra ℝ R] [HasSummableGeomSeries R] in
theorem groupSecondShift_axes_dot (A : ℝ→R) (hU : ∀ x, IsUnit (A x)) (x h k : ℝ) :
    groupSecondShiftDot A x 0 k=1 ∧ groupSecondShiftDot A x h 0=1 := by
  constructor
  · unfold groupSecondShiftDot
    rw [groupFirstShift_zero_dot A x (hU x),
      groupFirstShift_zero_dot A (x+k) (hU (x+k)),Ring.inverse_one,mul_one]
  · unfold groupSecondShiftDot
    rw [add_zero]
    have hI : IsUnit (Ring.inverse (A x)) := by
      obtain ⟨u,hu⟩ := hU x
      rw [← hu,Ring.inverse_unit]
      exact (u⁻¹ : Rˣ).isUnit
    exact Ring.inverse_mul_cancel _ (hI.mul (hU (x+h)))

omit [HasSummableGeomSeries R] in
theorem groupFirstShift_derivative_at_zero_dot (A DA : ℝ→R) (x : ℝ)
    (hA : HasDerivAt A (DA x) x) :
    HasDerivAt (groupFirstShiftDot A x) (groupBodyVelocityDot A DA x) 0 := by
  have hs : HasDerivAt (fun h : ℝ => x+h) 1 0 := (hasDerivAt_id 0).const_add x
  have h := hA.scomp_of_eq 0 hs (by simp)
  unfold groupFirstShiftDot groupBodyVelocityDot
  simpa only [one_smul,Function.comp_def] using h.const_mul (Ring.inverse (A x))

/-- Differentiating in h on the h=0 axis gives the literal difference
B(x+k)-B(x). The inverse derivative is actually derived above. -/
theorem groupSecondShift_h_derivative_zero_dot (A DA : ℝ→R)
    (hU : ∀ x, IsUnit (A x)) (hA : ∀ x, HasDerivAt A (DA x) x)
    (x k : ℝ) :
    HasDerivAt (fun h => groupSecondShiftDot A x h k)
      (-groupBodyVelocityDot A DA x+groupBodyVelocityDot A DA (x+k)) 0 := by
  have hV := groupFirstShift_derivative_at_zero_dot A DA x (hA x)
  have hVk := groupFirstShift_derivative_at_zero_dot A DA (x+k) (hA (x+k))
  have hV0 := groupFirstShift_zero_dot A x (hU x)
  have hVk0 := groupFirstShift_zero_dot A (x+k) (hU (x+k))
  have hInv := inverse_curve_hasDerivAt_dot (groupFirstShiftDot A x) 0 _
    hV (by rw [hV0];exact isUnit_one)
  have hInv' : HasDerivAt (fun h => Ring.inverse (groupFirstShiftDot A x h))
      (-groupBodyVelocityDot A DA x) 0 := by
    simpa only [hV0,Ring.inverse_one,one_mul,mul_one] using hInv
  unfold groupSecondShiftDot
  have h := hInv'.mul hVk
  simp only [hV0,hVk0,Ring.inverse_one,one_mul,mul_one] at h
  exact h

theorem groupSecondShift_mixed_derivative_dot (A DA DB : ℝ→R)
    (hU : ∀ x, IsUnit (A x)) (hA : ∀ x, HasDerivAt A (DA x) x)
    (hB : ∀ x, HasDerivAt (groupBodyVelocityDot A DA) (DB x) x) (x : ℝ) :
    HasDerivAt (fun k => deriv (fun h => groupSecondShiftDot A x h k) 0) (DB x) 0 := by
  have he : (fun k => deriv (fun h => groupSecondShiftDot A x h k) 0) =
      fun k => -groupBodyVelocityDot A DA x+groupBodyVelocityDot A DA (x+k) :=
    funext fun k => (groupSecondShift_h_derivative_zero_dot A DA hU hA x k).deriv
  rw [he]
  have hs : HasDerivAt (fun k:ℝ => x+k) 1 0 := (hasDerivAt_id 0).const_add x
  simpa only [one_smul,Function.comp_def] using ((hB x).scomp_of_eq 0 hs (by simp)).const_add
    (-groupBodyVelocityDot A DA x)

theorem groupSecondShift_mixed_x_derivative_dot (A DA DB : ℝ→R)
    (hU : ∀ x, IsUnit (A x)) (hA : ∀ x, HasDerivAt A (DA x) x)
    (hB : ∀ x, HasDerivAt (groupBodyVelocityDot A DA) (DB x) x)
    (x : ℝ) (DDB : R) (hDB : HasDerivAt DB DDB x) :
    HasDerivAt (fun t => deriv (fun k => deriv (fun h => groupSecondShiftDot A t h k) 0) 0)
      DDB x := by
  have he : (fun t => deriv (fun k => deriv (fun h => groupSecondShiftDot A t h k) 0) 0)=DB :=
    funext fun t => (groupSecondShift_mixed_derivative_dot A DA DB hU hA hB t).deriv
  rwa [he]

end Group

section Factor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Actual double-axis factor using FTC and signed interval change of
variable, valid also when h=0 or k=0.  The mixed derivative family M is
evaluated at scaled points in the local rectangle. -/
theorem two_axis_factor_exact_dot (F Dh M : ℝ→ℝ→E)
    (hx : ∀ a,F a 0=0) (hy : ∀ b,F 0 b=0)
    (hDh : ∀ a b,HasDerivAt (fun t=>F t b) (Dh a b) a)
    (hM : ∀ a b,HasDerivAt (fun t=>Dh a t) (M a b) b)
    (hcDh : ∀ b, Continuous (fun t=>Dh t b))
    (hcM : ∀ a,Continuous (fun t=>M a t)) (h k : ℝ) :
    F h k = (h*k) • (∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, M (h*s) (k*t)) := by
  have ha (s:ℝ) : Dh s 0=0 :=
    zero_axis_derivative_dot F Dh s hx (hDh s 0)
  have hInner (s:ℝ) : Dh s k = k • (∫ t in (0:ℝ)..1,M s (k*t)) := by
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hM s t) ((hcM s).intervalIntegrable 0 k)
    rw [ha s,sub_zero] at hi
    rw [← hi]
    have he := intervalIntegral.smul_integral_comp_mul_left (f := fun t=>M s t)
      (a := (0:ℝ)) (b := (1:ℝ)) k
    simpa only [mul_zero,mul_one] using he.symm
  have ho := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hDh t k) ((hcDh k).intervalIntegrable 0 h)
  rw [hy,sub_zero] at ho
  calc
    _ = ∫ s in (0:ℝ)..h,Dh s k := ho.symm
    _ = h • (∫ s in (0:ℝ)..1,Dh (h*s) k) := by
      have he := intervalIntegral.smul_integral_comp_mul_left (f := fun s=>Dh s k)
        (a := (0:ℝ)) (b := (1:ℝ)) h
      simpa only [mul_zero,mul_one] using he.symm
    _ = h • (∫ s in (0:ℝ)..1,k • (∫ t in (0:ℝ)..1,M (h*s) (k*t))) := by simp_rw [hInner]
    _ = _ := by rw [intervalIntegral.integral_smul,smul_smul]

omit [CompleteSpace E] in
/-- The factor is continuous jointly with any further real parameter,
including across both shift axes, for continuous mixed partials.
The analytic group application obtains this on a neighborhood by the
actual local analytic extension/cutoff. -/
theorem two_axis_factor_continuous_dot (M : ℝ→ℝ→ℝ→E)
    (hM : Continuous (fun p : ℝ×ℝ×ℝ => M p.1 p.2.1 p.2.2)) :
    Continuous (fun p : ℝ×ℝ×ℝ =>
      ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1,M p.1 (p.2.1*s) (p.2.2*t)) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun p : (ℝ×ℝ×ℝ)×ℝ =>
    ∫ t in (0:ℝ)..1,M p.1.1 (p.1.2.1*p.2) (p.1.2.2*t))
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun p : ((ℝ×ℝ×ℝ)×ℝ)×ℝ =>
    M p.1.1.1 (p.1.1.2.1*p.1.2) (p.1.1.2.2*p.2))
  exact hM.comp (f := fun p : ((ℝ×ℝ×ℝ)×ℝ)×ℝ =>
    (p.1.1.1,p.1.1.2.1*p.1.2,p.1.1.2.2*p.2)) (by fun_prop)

#print axioms inverse_curve_hasDerivAt_dot
#print axioms groupFirstShift_zero_dot
#print axioms groupSecondShift_axes_dot
#print axioms groupFirstShift_derivative_at_zero_dot
#print axioms groupSecondShift_h_derivative_zero_dot
#print axioms groupSecondShift_mixed_derivative_dot
#print axioms groupSecondShift_mixed_x_derivative_dot
#print axioms two_axis_factor_exact_dot
#print axioms two_axis_factor_continuous_dot

end Factor
end Wigner.SupplementPV

