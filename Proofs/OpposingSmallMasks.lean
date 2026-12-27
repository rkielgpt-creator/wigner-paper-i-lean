module
public import OpposingSmallSymbol
public import OpposingSmallSupport

@[expose] public section

noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Filter FourierTransform Real Set InverseCutoff OpposingGlobal OpposingGlobal.Swap
open scoped SchwartzMap RealInnerProductSpace Real

variable {d : ℕ} {R q r L : ℝ}
open OpposingTemporal.Stationary.Low
open Wigner.Opposing.Tube

variable {ε β δ μ A a b s γ₀ : ℝ}

/-- The Y annulus is fixed by the energy bounds on the initial sector.
Its inner radius determines the normalized frequency radius. Only then
do we shrink the X support and the detuning interval. -/
theorem select_masks (w : LowWindow β δ μ A a b) (ε : ℝ) :
    ∃ s γ₀ : ℝ, s ≤ a ∧ γ₀ ≤ δ ∧ SupportChoice A b (shellInner ε a) s γ₀ :=
  w.select (shellInner_pos ε w.inner)

/-- In normalized physical coordinates the additional Y cutoff leaves
the X-localized kernel unchanged on the stationary time window. -/
theorem position_identity (w : LowWindow β δ μ A a b)
    (hc : SupportChoice A b r s γ₀) (hs : s ≤ a)
    (hR : 0 < R) (hq : 0 < q)
    {p : ℝ × ℝ} (hp : p ∈ disk δ) {z : ℝ} (hz : z ∈ times)
    (x y : Cart d) (hn : nearTime μ (deriv (timeA β p) z) (deriv (timeC β p) z)
      (‖x‖^2) (‖y‖^2)) :
    ((diskMask (s/2)).physical d (√R)).fn (√R • x.ofLp) *
      ((annularMask a b).physical d (q*√R)).fn ((q*√R) • y.ofLp) =
      ((diskMask (s/2)).physical d (√R)).fn (√R • x.ofLp) := by
  have ht := Real.sqrt_pos.mpr hR
  rw [EnergyMask.physical_normalized _ ht x,
    EnergyMask.physical_normalized _ (mul_pos hq ht) y]
  rcases le_total s ‖x‖ with hx|hx
  · have h₀ := diskMask_zero (half_pos hc.out_pos) (by linarith : 2*(s/2) ≤ ‖x‖)
    rw [h₀,zero_mul]
  · obtain ⟨h₁,h₂⟩ := w.annulus p hp z hz _ _ (norm_nonneg x) (norm_nonneg y) (hx.trans hs) hn
    rw [annularMask_one w.inner h₁ h₂,mul_one]

theorem support_for_gradient (w : LowWindow β δ μ A a b)
    (hc : SupportChoice A b r s γ₀)
    {x y : Cart d} (hx : (diskMask (s/2)).fn (‖x‖^2) ≠ 0)
    (hy : (annularMask a b).fn (‖y‖^2) ≠ 0) : ‖x‖ ≤ s ∧ ‖y‖ ≤ 2*b := by
  constructor
  · by_contra! h
    exact hx (diskMask_zero (half_pos hc.out_pos) (by linarith : 2*(s/2) ≤ ‖x‖))
  · by_contra! h
    exact hy (annularMask_outer a w.outer h.le)

theorem selected_mask_shell (d : ℕ) (w : LowWindow β δ μ A a b)
    (hR : 0 < R) (hq : 0 < q) (ε : ℝ) :
    Flandrin.OpposingCutoff.Small.Shell (R*q) (shellInner ε a)
      (normalized (scaler d hR) (transform d ε ((annularMask a b).physical d (q*√R)).position)) :=
  normalized_annular_shell d hR hq ε w.inner b

#print axioms select_masks
#print axioms position_identity
#print axioms support_for_gradient
#print axioms selected_mask_shell
end Flandrin.OpposingCutoff.Small
