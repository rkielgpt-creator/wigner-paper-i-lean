module
public import CarrierSamples
public import CarrierVerticalProfile
public import CarrierVerticalConvex

@[expose] public section

/-!
# Vertical maximum principle under a finite index bound

Paper I, Theorem 3.2, equation (3.5). The hypotheses here take the
entire extension as input. No growth hypothesis on that extension
is used.
-/
noncomputable section
namespace Wigner.NegativeCorrection
open Filter Flandrin
open scoped Topology

set_option maxHeartbeats 800000 in
/-- Mixed derivatives of the difference profile on two vertical carriers. -/
theorem vertical_mixed {g : ℝ → ℝ} (ha : ∀ t, AnalyticAt ℝ g t) (a b : ℝ) :
    HasDerivAt (fun r => g ((r-b)/2)) (deriv g ((a-b)/2) / 2) a ∧
    HasDerivAt (fun r => deriv g ((a-r)/2) / 2)
      (-(deriv (deriv g) ((a-b)/2)) / 4) b := by
  constructor
  · have h := (ha ((a-b)/2)).differentiableAt.hasDerivAt.comp a
      (((hasDerivAt_id' a).sub_const b).div_const 2)
    rw [show deriv g ((a-b)/2) / 2 = deriv g ((a-b)/2) * (1 / 2) by ring]
    exact h
  · have h₁ : HasDerivAt (fun t : ℝ => (a-t)/2) (-1/2) b :=
      ((hasDerivAt_id' b).const_sub a).div_const 2
    have h₂ : HasDerivAt (deriv g) (deriv (deriv g) ((a-b)/2)) ((a-b)/2) :=
      (ha ((a-b)/2)).deriv.differentiableAt.hasDerivAt
    have h₃ : HasDerivAt (fun t => deriv g ((a-t)/2))
        (deriv (deriv g) ((a-b)/2) * (-1/2)) b := HasDerivAt.comp (h₂ := deriv g) (h := fun t : ℝ => (a-t)/2) (h₂' := deriv (deriv g) ((a-b)/2)) (h' := -1/2) b h₂ h₁
    have h := h₃.div_const 2
    rw [show -(deriv (deriv g) ((a-b)/2)) / 4 =
      deriv (deriv g) ((a-b)/2) * (-1 / 2) / 2 by ring]
    exact h

theorem finite_index_vertical {F : ℂ → ℂ} {k : ℕ}
    (hF : Differentiable ℂ F) (hr : ∀ t : ℝ, (F t).im = 0)
    (hk : IndexLE (subgraphForm (fun q : ℝ => (F q).re)) k)
    (x y : ℝ) : (F ((x : ℂ) + (y : ℂ) * Complex.I)).re ≤ (F x).re := by
  let g := verticalProfile F x
  have hg : ∀ t, AnalyticAt ℝ g t := verticalProfile_analytic hF x
  by_contra! h
  obtain ⟨t,ht,ht'⟩ := exists_verticalProfile_pos_deriv2_ne_zero hF hr
    (show 0 < verticalProfile F x y from sub_pos.mpr h)
  let D (a b : ℝ) := g ((a-b)/2)
  let G (a b : ℝ) := deriv g ((a-b)/2) / 2
  let H (a b : ℝ) := -(deriv (deriv g) ((a-b)/2)) / 4
  have hD : Continuous D.uncurry :=
    (show Continuous g from continuous_iff_continuousAt.mpr
      (fun s => (hg s).continuousAt)).comp ((continuous_fst.sub continuous_snd).div_const 2)
  have hH : Continuous H.uncurry :=
    ((show Continuous (deriv (deriv g)) from continuous_iff_continuousAt.mpr
      (fun s => (hg s).deriv.deriv.continuousAt)).comp
      ((continuous_fst.sub continuous_snd).div_const 2)).neg.div_const 4
  have hzero (a : ℝ) : D a a = 0 := by
    simp only [D, sub_self, zero_div, g, verticalProfile_zero]
  have hev : (2*t-0)/2 = t := by ring
  have hpos : 0 < D (2*t) 0 := by unfold D; rw [hev]; exact ht
  have hne : H (2*t) 0 ≠ 0 := by
    unfold H
    rw [hev]
    exact div_ne_zero (neg_ne_zero.mpr ht') (by norm_num)
  have hτ : Tendsto (fun L : ℝ => 2 * L) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  obtain ⟨pts,hpts⟩ := exists_negative_carrier (K := verticalCarrier F x) (D := D)
    (f := id) (g := id) (u := 2*t) (v := 0) (G := G) (H := H) hτ
    (verticalCarrier_swap hF hr x) (verticalCarrier_ne_zero hr x) (verticalCarrier_rate hr x)
    hzero hpos hD.continuousAt hD.continuousAt hD.continuousAt
    (Eventually.of_forall fun p => vertical_mixed hg p.1 p.2)
    (Eventually.of_forall fun _ => hH.continuousAt) hne k
  obtain ⟨L,hL,hi⟩ := (hpts.and (verticalCarrier_index hF hr hk x pts)).exists
  exact hL hi

theorem finite_index_convex {F : ℂ → ℂ} {k : ℕ}
    (hF : Differentiable ℂ F) (hr : ∀ t : ℝ, (F t).im = 0)
    (hk : IndexLE (subgraphForm (fun q : ℝ => (F q).re)) k) :
    ConvexOn ℝ Set.univ (fun x : ℝ => (F x).re) :=
  convexOn_of_verticalProfile_nonpos hF fun x t =>
    sub_nonpos.mpr (finite_index_vertical hF hr hk x t)

#print axioms finite_index_vertical
#print axioms finite_index_convex
end Wigner.NegativeCorrection
