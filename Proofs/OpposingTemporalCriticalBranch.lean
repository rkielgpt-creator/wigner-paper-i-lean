module
public import OpposingTemporalCriticalSystem

@[expose] public section

/-!
A smooth parametrization of the critical branch suffices for the second
temporal bound. The two smallness products encode the two regimes of the
lemma: D₂ φ_UU is small in both, while D₂(φ_UW/ρ²) is small either because
φ_UW is small at ρ = 1 or because D₂ itself is small.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open Flandrin.OpposingCutoff Flandrin.OpposingByParts
open scoped Interval
attribute [local instance] Measure.Subtype.measureSpace

def temporalPhase (α γ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (ρ z w t : ℝ) :=
  z - α z*t - γ z*ρ^2*w + φ t w

def point (z t : ℝ → ℝ → ℝ) (x w : ℝ) : Plane := (z x w,t x w)

def value (α γ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (ρ : ℝ) (z t : ℝ → ℝ → ℝ) (x w : ℝ) :=
  phi (temporalPhase α γ φ ρ) x w (point z t x w)

structure Path (a b μ M ρ R : ℝ) (α γ : ℝ → ℝ) (φ z t q u v : ℝ → ℝ → ℝ) : Prop where
  solves : ∀ w, system α γ φ ρ w (fun x => z x w) (fun x => t x w) (fun x => q x w)
  smooth : ∀ x ∈ band R, ∀ w, DifferentiableAt ℝ (fun s => z s w) x ∧
    DifferentiableAt ℝ (fun s => t s w) x
  valueJet : ∀ x ∈ band R, phaseJet a b (value α γ φ ρ z t x) (q x) (u x) (v x)
  jets : ∀ x ∈ band R, ∃ J A C D E H : TwoJet,
    (∀ w, HasDerivAt (fun s => q s w) (J.val w) x ∧
      HasDerivAt (fun s => u s w) (J.d w) x ∧ HasDerivAt (fun s => v s w) (J.dd w) x) ∧
    (∀ w, coefficients α γ φ ρ w (z x w) (t x w)
      (A.val w) (C.val w) (D.val w) (E.val w) (H.val w)) ∧
    (∀ w ∈ [[a,b]], A.bounded M w ∧ C.bounded M w ∧ D.bounded M w ∧
      E.bounded M w ∧ H.bounded M w) ∧
    (∀ w ∈ [[a,b]], μ ≤ A.val w ∧ μ ≤ C.val w) ∧
    (∀ w ∈ [[a,b]], |D.val w*E.val w| ≤ μ^2/2 ∧ |D.val w*H.val w| ≤ μ^2/2)

variable {a b c d z₀ z₁ μ M ρ R N F L p K B G : ℝ}
    {α γ : ℝ → ℝ} {φ z t q u v : ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ → ℂ}

theorem Path.branch (h : Path a b μ M ρ R α γ φ z t q u v) :
    branch a b μ M ρ R q u v := by
  intro x hx
  obtain ⟨J,A,C,D,E,H,hj,hc,hb,hs,hm⟩ := h.jets x hx
  refine ⟨J,A,C,D,E,H,⟨hb,hs,hm,?_⟩,hj⟩
  intro w
  exact (h.solves w).differentiate (h.smooth x hx w).1 (h.smooth x hx w).2 (hc w) (hj w).1

theorem temporal_branch (h : Physical a b c d z₀ z₁ R N F L p ρ (temporalPhase α γ φ ρ) H)
    (hK : 0 ≤ K) (hB : 1 ≤ B) (hG : 0 ≤ G) (hμ : 0 < μ) (hM : 0 < M)
    (hp : Path a b μ M ρ R α γ φ z t q u v)
    (hf : ∀ s ∈ band R, ∃ U V Q T, Frame a b (box c d z₀ z₁) p K B F G
      (phi (temporalPhase α γ φ ρ) s) (entry H) (point z t s)
      (value α γ φ ρ z t s) U V Q T)
    (f : energy a b) :
    MemLp (applyKernel (original z₀ z₁ L ρ (temporalPhase α γ φ ρ) H) f) 2 ∧
    ltwo (applyKernel (original z₀ z₁ L ρ (temporalPhase α γ φ ρ) H) f) ≤
      refinedCost a b c d z₀ z₁ R N F K B G ((μ^2/2)/(8*M^2))
        (ratioCost (μ^2/2) (8*M^2)) * √p * ‖f‖ :=
  temporal_refined h hK hB hG hμ hM hf hp.valueJet hp.branch f

#print axioms temporal_branch
end Flandrin.OpposingTemporal.Stationary
