module
public import WignerSupplementMixedAxisRemainderDot
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section
/-! The actual finite second-order mixed-axis subtraction in the
separated-band argument of Supplement (5.4), distinct from the cubic
comparison error used earlier in the input-band estimate. -/
open Set MeasureTheory
open scoped Interval
namespace Wigner.SupplementPV

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def separatedMixedDot (F:ℝ→ℝ→E) (x y:ℝ) : E :=
  F x y-F x 0-(F 0 y-F 0 0)

def separatedXAxisDot (F:ℝ→ℝ→E) (x:ℝ) : E := F x 0-F 0 0
def separatedYAxisDot (F:ℝ→ℝ→E) (y:ℝ) : E := F 0 y-F 0 0

theorem separated_axis_decompose_dot (F:ℝ→ℝ→E) (x y:ℝ) :
    F x y=separatedMixedDot F x y+separatedXAxisDot F x+separatedYAxisDot F y+F 0 0 := by
  unfold separatedMixedDot separatedXAxisDot separatedYAxisDot
  abel

theorem separatedMixed_zero_dot (F:ℝ→ℝ→E) (y:ℝ) :
    separatedMixedDot F 0 y=0 := by simp [separatedMixedDot]

/-- Literal mixed term gains |x y| from the actual mixed derivative.
No vanishing first derivatives of F or commuting operators assumed. -/
theorem separatedMixed_bound_dot (F Dx Dxy:ℝ→ℝ→E) {R C:ℝ}
    (hCx:∀ y,|y|≤R→ContinuousOn (fun x=>Dx x y) (Icc (-R) R))
    (hCy:∀ x,|x|≤R→ContinuousOn (fun y=>Dxy x y) (Icc (-R) R))
    (hDx:∀ x y,|x|≤R→|y|≤R→HasDerivAt (fun u=>F u y) (Dx x y) x)
    (hDxy:∀ x y,|x|≤R→|y|≤R→HasDerivAt (fun v=>Dx x v) (Dxy x y) y)
    (hbound:∀ x y,|x|≤R→|y|≤R→‖Dxy x y‖≤C)
    {x y:ℝ} (hx:|x|≤R) (hy:|y|≤R) :
    ‖separatedMixedDot F x y‖≤C*|x| * |y| := by
  have hz : |(0:ℝ)|≤R := by simpa using (abs_nonneg x).trans hx
  have hDxDiff (t:ℝ) (ht:|t|≤R) : ‖Dx t y-Dx t 0‖≤C*|y| :=
    signed_FTC_distance_bound_dot hy (fun v=>Dx t v) (fun v=>Dxy t v)
      (fun v hv=>hDxy t v ht hv) (hCy t ht) (fun v hv=>hbound t v ht hv)
  have hd (t:ℝ) (ht:|t|≤R) :
      HasDerivAt (fun u=>separatedMixedDot F u y) (Dx t y-Dx t 0) t := by
    unfold separatedMixedDot
    simpa only [sub_zero] using! ((hDx t y ht hy).sub (hDx t 0 ht hz)).sub
      (hasDerivAt_const t (F 0 y-F 0 0))
  have h:=signed_FTC_distance_bound_dot hx (fun u=>separatedMixedDot F u y)
    (fun u=>Dx u y-Dx u 0) hd ((hCx y hy).sub (hCx 0 hz)) hDxDiff
  rw [separatedMixed_zero_dot F y,sub_zero] at h
  calc
    _ ≤ C*|y| * |x| := h
    _ = _ := by ring

theorem separatedXAxis_bound_dot (F Dx:ℝ→ℝ→E) {R C:ℝ} {x:ℝ}
    (hx:|x|≤R)
    (hd:∀ t,|t|≤R→HasDerivAt (fun u=>F u 0) (Dx t 0) t)
    (hc:ContinuousOn (fun u=>Dx u 0) (Icc (-R) R))
    (hb:∀ t,|t|≤R→‖Dx t 0‖≤C) :
    ‖separatedXAxisDot F x‖≤C*|x| :=
  signed_FTC_distance_bound_dot hx _ _ hd hc hb

theorem separatedYAxis_bound_dot (F Dy:ℝ→ℝ→E) {R C:ℝ} {y:ℝ}
    (hy:|y|≤R)
    (hd:∀ t,|t|≤R→HasDerivAt (fun v=>F 0 v) (Dy 0 t) t)
    (hc:ContinuousOn (fun v=>Dy 0 v) (Icc (-R) R))
    (hb:∀ t,|t|≤R→‖Dy 0 t‖≤C) :
    ‖separatedYAxisDot F y‖≤C*|y| :=
  signed_FTC_distance_bound_dot hy _ _ hd hc hb

#print axioms separated_axis_decompose_dot
#print axioms separatedMixed_zero_dot
#print axioms separatedMixed_bound_dot
#print axioms separatedXAxis_bound_dot
#print axioms separatedYAxis_bound_dot
end Wigner.SupplementPV

