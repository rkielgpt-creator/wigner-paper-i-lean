module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

/-! Actual C³ mixed-axis remainder estimate for the comparison step of
Supplement Lemma 5.2.  It works for noncommutative Cayley matrix entries
in their normed real vector space and for either sign of x,y.
If a relative logarithm vanishes on both axes, and its (1,1) coefficient
at the origin vanishes, bounded third mixed derivatives give
O(|xy|(|x|+|y|)). No commutativity or asymptotic-only assumption. -/

open MeasureTheory Set
open scoped Interval

namespace Wigner.SupplementPV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem abs_le_of_mem_uIcc_zero_dot {t s : ℝ} (hs : s ∈ uIcc 0 t) : |s| ≤ |t| := by
  by_cases h : 0 ≤ t
  · rw [uIcc_of_le h] at hs
    rw [abs_of_nonneg hs.1,abs_of_nonneg h]
    exact hs.2
  · have h' : t ≤ 0 := le_of_not_ge h
    rw [uIcc_of_ge h'] at hs
    rw [abs_of_nonpos hs.2,abs_of_nonpos h']
    linarith [hs.1]

private theorem zero_to_cube_subset_dot {R t : ℝ} (ht : |t| ≤ R) :
    uIcc 0 t ⊆ Icc (-R) R := by
  intro s hs
  exact abs_le.mp ((abs_le_of_mem_uIcc_zero_dot hs).trans ht)

/-- Generic quantitative FTC on a signed interval starting at zero. -/
theorem signed_FTC_distance_bound_dot {R t C : ℝ} (ht : |t| ≤ R)
    (F DF : ℝ → E)
    (hd : ∀ s, |s| ≤ R → HasDerivAt F (DF s) s)
    (hc : ContinuousOn DF (Icc (-R) R))
    (hbound : ∀ s, |s| ≤ R → ‖DF s‖ ≤ C) :
    ‖F t-F 0‖ ≤ C*|t| := by
  have hsub := zero_to_cube_subset_dot ht
  have hI : IntervalIntegrable DF volume 0 t := (hc.mono hsub).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hd s (abs_le.mpr (hsub hs))) hI
  rw [← hFTC]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t) (f := DF)
    (fun s hs => hbound s (abs_le.mpr (hsub (uIoc_subset_uIcc hs))))

omit [CompleteSpace E] in
/-- Differentiating a literal zero axis gives zero, not merely a small
uncontrolled first derivative. -/
theorem zero_axis_derivative_dot (F DF : ℝ → ℝ → E) (x : ℝ)
    (haxis : ∀ t, F t 0 = 0)
    (hd : HasDerivAt (fun t => F t 0) (DF x 0) x) :
    DF x 0 = 0 := by
  have h : HasDerivAt (fun _ : ℝ => (0:E)) (DF x 0) x := by
    convert hd using 1
    funext t
    exact (haxis t).symm
  exact h.unique (hasDerivAt_const x (0:E))

/-- Bounded third mixed derivatives give the linear bound for the mixed
second derivative.  Dx,Dy are actual derivatives of M, the mixed second
derivative, in the indicated directions. -/
theorem mixed_derivative_linear_bound_dot
    (R C : ℝ) (M Dx Dy : ℝ → ℝ → E)
    (hM0 : M 0 0 = 0)
    (hDx : ∀ x y, |x| ≤ R → |y| ≤ R →
      HasDerivAt (fun t => M t y) (Dx x y) x)
    (hDy : ∀ x y, |x| ≤ R → |y| ≤ R →
      HasDerivAt (fun t => M x t) (Dy x y) y)
    (hcx : ∀ y, |y| ≤ R → ContinuousOn (fun t => Dx t y) (Icc (-R) R))
    (hcy : ∀ x, |x| ≤ R → ContinuousOn (fun t => Dy x t) (Icc (-R) R))
    (hbx : ∀ x y, |x| ≤ R → |y| ≤ R → ‖Dx x y‖ ≤ C)
    (hby : ∀ x y, |x| ≤ R → |y| ≤ R → ‖Dy x y‖ ≤ C)
    (x y : ℝ) (hx : |x| ≤ R) (hy : |y| ≤ R) :
    ‖M x y‖ ≤ C*(|x|+|y|) := by
  have hR : 0 ≤ R := (abs_nonneg x).trans hx
  have hz : |(0:ℝ)| ≤ R := by simpa using hR
  have h₁ := signed_FTC_distance_bound_dot hx (fun t => M t y) (fun t => Dx t y)
    (fun t ht => hDx t y ht hy) (hcx y hy) (fun t ht => hbx t y ht hy)
  have h₂ := signed_FTC_distance_bound_dot hy (fun t => M 0 t) (fun t => Dy 0 t)
    (fun t ht => hDy 0 t hz ht) (hcy 0 hz) (fun t ht => hby 0 t hz ht)
  have heq : M x y = (M x y - M 0 y)+(M 0 y-M 0 0) := by
    rw [hM0]
    abel
  calc
    _ = ‖(M x y-M 0 y)+(M 0 y-M 0 0)‖ := congrArg norm heq
    _ ≤ ‖M x y-M 0 y‖+‖M 0 y-M 0 0‖ := norm_add_le _ _
    _ ≤ C*|x|+C*|y| := add_le_add h₁ h₂
    _ = _ := by ring

/-- Actual mixed-axis factor estimate from two applications of the FTC.
The zero-axis statements and the local mixed-partial inequality are
explicit, with all integration paths staying inside the closed cube. -/
theorem mixed_axis_remainder_bound_dot
    (R C : ℝ) (hC : 0 ≤ C) (F Dx M : ℝ → ℝ → E)
    (haxisX : ∀ t, F t 0=0) (haxisY : ∀ t, F 0 t=0)
    (hDx : ∀ x y, |x| ≤ R → |y| ≤ R →
      HasDerivAt (fun t => F t y) (Dx x y) x)
    (hM : ∀ x y, |x| ≤ R → |y| ≤ R →
      HasDerivAt (fun t => Dx x t) (M x y) y)
    (hcX : ∀ y, |y| ≤ R → ContinuousOn (fun t => Dx t y) (Icc (-R) R))
    (hcM : ∀ x, |x| ≤ R → ContinuousOn (fun t => M x t) (Icc (-R) R))
    (hMbound : ∀ x y, |x| ≤ R → |y| ≤ R → ‖M x y‖ ≤ C*(|x|+|y|))
    (x y : ℝ) (hx : |x| ≤ R) (hy : |y| ≤ R) :
    ‖F x y‖ ≤ C*|x| *|y| *(|x|+|y|) := by
  have hR : 0 ≤ R := (abs_nonneg x).trans hx
  have hz : |(0:ℝ)| ≤ R := by simpa using hR
  have hDx0 (t : ℝ) (ht : |t| ≤ R) : Dx t 0 = 0 :=
    zero_axis_derivative_dot F Dx t haxisX (hDx t 0 ht hz)
  have hb (t : ℝ) (ht : |t| ≤ R) :
      ‖Dx t y‖ ≤ C*(|t|+|y|)*|y| := by
    -- Use the more precise bound only on the segment [0,y], not the full cube.
    have hsub := zero_to_cube_subset_dot hy
    have hI : IntervalIntegrable (fun s => M t s) volume 0 y :=
      ((hcM t ht).mono hsub).intervalIntegrable
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hM t s ht (abs_le.mpr (hsub hs))) hI
    have hbound : ‖∫ s in (0:ℝ)..y, M t s‖ ≤ C*(|t|+|y|)*|y| := by
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0:ℝ)) (b := y) (f := fun s => M t s) (C := C*(|t|+|y|))
        (fun s hs => (hMbound t s ht (abs_le.mpr (hsub (uIoc_subset_uIcc hs)))).trans
          (mul_le_mul_of_nonneg_left (add_le_add_right
            (abs_le_of_mem_uIcc_zero_dot (uIoc_subset_uIcc hs)) _) hC))
    rw [hFTC,hDx0 t ht,sub_zero] at hbound
    exact hbound
  have hsubx := zero_to_cube_subset_dot hx
  have hI : IntervalIntegrable (fun t => Dx t y) volume 0 x :=
    ((hcX y hy).mono hsubx).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hDx t y (abs_le.mpr (hsubx ht)) hy) hI
  have hbound : ‖∫ t in (0:ℝ)..x, Dx t y‖ ≤ C*(|x|+|y|)*|y| *|x| := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := x) (f := fun t => Dx t y) (C := C*(|x|+|y|)*|y|)
      (fun t ht => (hb t (abs_le.mpr (hsubx (uIoc_subset_uIcc ht)))).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (add_le_add_left (abs_le_of_mem_uIcc_zero_dot (uIoc_subset_uIcc ht)) _) hC)
          (abs_nonneg _)))
  rw [hFTC,haxisY,sub_zero] at hbound
  calc
    _ ≤ C*(|x|+|y|)*|y| *|x| := hbound
    _ = _ := by ring

#print axioms signed_FTC_distance_bound_dot
#print axioms zero_axis_derivative_dot
#print axioms mixed_derivative_linear_bound_dot
#print axioms mixed_axis_remainder_bound_dot

end Wigner.SupplementPV

