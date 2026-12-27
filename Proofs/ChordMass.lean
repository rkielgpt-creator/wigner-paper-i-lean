module
public import InteriorBoundary
public import SegmentMass

@[expose] public section

/-!
Endpoint control for the actual normalized chord transform in bp:interior.
The bound is uniform in the height s and in the location of the interval,
provided the four displayed bounds hold along the horizontal path.
-/

noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Wigner.Fock
open scoped Interval

variable {V : Set ℂ} {g : ℂ → ℂ} {a b l r s M : ℝ} {z : ℂ}

/-- Only the derivative hitting the square root has an endpoint singularity. -/
theorem norm_normalized_deriv_le (hV : Convex ℝ V) (ho : IsOpen V)
    (hg : AnalyticOnNhd ℂ g V) (ha : (a : ℂ) ∈ V) (hb : (b : ℂ) ∈ V)
    (hab : a < b) (hz : z ∈ V) (hi : 0 < z.im)
    (hF : ‖interiorF g a b z‖ ≤ M) (hG : ‖g z‖ ≤ M)
    (hD : ‖deriv g z‖ ≤ M) (hR : ‖segmentRoot a b z‖ ≤ M) :
    ‖1 - deriv (normalized g a b) z‖ ≤ M + M * M + M * ‖deriv (segmentRoot a b) z‖ := by
  have hM := (norm_nonneg _).trans hG
  have hd := (analyticAt_segmentRoot (a := a) (b := b)
    (segment_slitPlane hi)).differentiableAt.hasDerivAt
  have he : deriv (cutTerm g a b) z =
      Complex.I * deriv (segmentRoot a b) z * g z +
        Complex.I * segmentRoot a b z * deriv g z :=
    ((hd.const_mul Complex.I).fun_mul (hg z hz).differentiableAt.hasDerivAt).deriv
  rw [normalized_deriv hV ho hg ha hb hab hz hi, he]
  refine (norm_add_le _ _).trans ((add_le_add hF (norm_add_le _ _)).trans ?_)
  simp only [norm_mul, Complex.norm_I, one_mul]
  have h₁ := mul_le_mul_of_nonneg_left hG (norm_nonneg (deriv (segmentRoot a b) z))
  have h₂ := mul_le_mul hR hD (norm_nonneg _) hM
  linarith

/-- Integrability of the actual complex response on any horizontal interval
inside the upper half-plane portion of V. -/
theorem intervalIntegrable_normalized_deriv (hV : Convex ℝ V) (ho : IsOpen V)
    (hg : AnalyticOnNhd ℂ g V) (ha : (a : ℂ) ∈ V) (hb : (b : ℂ) ∈ V)
    (hab : a < b) (hlr : l ≤ r) (hs : 0 < s)
    (hp : ∀ x ∈ Icc l r, (x : ℂ) + s * Complex.I ∈ V) :
    IntervalIntegrable (fun x : ℝ => 1 - deriv (normalized g a b) (x + s * Complex.I))
      volume l r := by
  let p (x : ℝ) := (x : ℂ) + s * Complex.I
  have cp : Continuous p := by unfold p; fun_prop
  have hi (x : ℝ) : 0 < (p x).im := by simpa [p] using hs
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hlr]
  have hc : ContinuousOn (fun x => interiorF g a b (p x) + deriv (cutTerm g a b) (p x))
      (Icc l r) := by
    intro x hx
    have hz := hp x hx
    have hF : ContinuousAt (interiorF g a b) (p x) :=
      continuousAt_const.sub ((halfHilbert_slice hV ho ha hb hg _ hz).deriv.continuousAt)
    have hT : AnalyticAt ℂ (cutTerm g a b) (p x) :=
      (analyticAt_const.fun_mul (analyticAt_segmentRoot
        (segment_slitPlane (hi x)))).fun_mul (hg _ hz)
    exact ((hF.add hT.deriv.continuousAt).comp cp.continuousAt).continuousWithinAt
  exact hc.congr (fun x hx => normalized_deriv hV ho hg ha hb hab (hp x hx) (hi x))

#print axioms norm_normalized_deriv_le
#print axioms intervalIntegrable_normalized_deriv

/-- Uniform short-interval bound for the normalized complement. Both endpoints
may move, and either or both may project into the interval of integration. -/
theorem integral_norm_normalized_deriv_le (hV : Convex ℝ V) (ho : IsOpen V)
    (hg : AnalyticOnNhd ℂ g V) (ha : (a : ℂ) ∈ V) (hb : (b : ℂ) ∈ V)
    (hab : a < b) (hlr : l ≤ r) (hs : 0 < s)
    (hp : ∀ x ∈ Icc l r, (x : ℂ) + s * Complex.I ∈ V)
    (hF : ∀ x ∈ Icc l r, ‖interiorF g a b (x + s * Complex.I)‖ ≤ M)
    (hG : ∀ x ∈ Icc l r, ‖g (x + s * Complex.I)‖ ≤ M)
    (hD : ∀ x ∈ Icc l r, ‖deriv g (x + s * Complex.I)‖ ≤ M)
    (hR : ∀ x ∈ Icc l r, ‖segmentRoot a b (x + s * Complex.I)‖ ≤ M) :
    (∫ x : ℝ in l..r, ‖1 - deriv (normalized g a b) (x + s * Complex.I)‖) ≤
      (r - l) * (M + M * M) + M * (r - l + 4 * Real.sqrt (b - a) * Real.sqrt (r - l)) := by
  have hM := (norm_nonneg _).trans (hG l (left_mem_Icc.mpr hlr))
  have h₁ := (intervalIntegrable_normalized_deriv hV ho hg ha hb hab hlr hs hp).norm
  have h₂ := ((continuous_segmentRoot_deriv_above a b hs).norm.intervalIntegrable (μ := volume) l r).const_mul M
  have hc : IntervalIntegrable (fun _ : ℝ => M + M * M) volume l r := intervalIntegrable_const
  calc
    _ ≤ ∫ x : ℝ in l..r, M + M * M + M * ‖deriv (segmentRoot a b) (x + s * Complex.I)‖ := by
      refine intervalIntegral.integral_mono_on hlr h₁ (hc.add h₂) ?_
      intro x hx
      exact norm_normalized_deriv_le hV ho hg ha hb hab (hp x hx) (by simpa using hs)
        (hF x hx) (hG x hx) (hD x hx) (hR x hx)
    _ ≤ _ := by
      rw [intervalIntegral.integral_add hc h₂, intervalIntegral.integral_const,
        smul_eq_mul, intervalIntegral.integral_const_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (integral_norm_deriv_segmentRoot_le hab hlr hs) hM)

#print axioms integral_norm_normalized_deriv_le

end Wigner.Strip.Interior
