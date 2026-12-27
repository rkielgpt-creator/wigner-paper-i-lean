module
public import OpposingSmallSupport
public import OpposingSmallPhase

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

variable {β δ μ A r R l h s U V : ℝ}

open Flandrin.OpposingCutoff.Small
open scoped SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {R₀ γ₀ : ℝ}

theorem LowWindow.grad_separation (w : LowWindow β δ μ A R₀ R)
    (hc : SupportChoice A R r s γ₀) (hg : γ₀ ≤ δ)
    {q t z : ℝ} (hq : 0 < q) (hq' : q ≤ δ) (ht : 0 < t)
    (hγ : |gamma β (q*z) t| ≤ γ₀) (hz : z ∈ times)
    {x y : E} (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ 2*R) :
    ‖Flandrin.OpposingCutoff.Small.grad (alpha β (q*z) t/q) (gamma β (q*z) t) y x‖ < r/2 :=
  Flandrin.OpposingCutoff.Small.grad_lt hx hy (w.physical hc hg hq hq' ht hγ hz).2

theorem LowWindow.flat [FiniteDimensional ℝ E] (w : LowWindow β δ μ A R₀ R)
    (hr : 0 < r) (hc : SupportChoice A R r s γ₀) (hg : γ₀ ≤ δ)
    {q t z : ℝ} (hq : 0 < q) (hq' : q ≤ δ) (ht : 0 < t)
    (hγ : |gamma β (q*z) t| ≤ γ₀) (hz : z ∈ times)
    {H : 𝓢(E,ℂ)} {y : E}
    (hx : ∀ x ∈ tsupport (H : E → ℂ), ‖x‖ ≤ s) (hy : ‖y‖ ≤ 2*R) :
    Flandrin.OpposingCutoff.flatOn
      (Flandrin.OpposingCutoff.Small.grad (alpha β (q*z) t/q) (gamma β (q*z) t) y)
      (Flandrin.OpposingCutoff.Small.low E hr) H 1 :=
  Flandrin.OpposingCutoff.Small.low_flat hr hx hy (w.physical hc hg hq hq' ht hγ hz).2

#print axioms LowWindow.grad_separation
#print axioms LowWindow.flat
end Flandrin.OpposingTemporal.Stationary.Low
