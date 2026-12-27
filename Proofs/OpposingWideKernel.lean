module
public import OpposingWideReduction

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingGlobal Flandrin.OpposingCutoff.Small
open Flandrin.OpposingTemporal.Stationary.Low Flandrin.OpposingShell
open scoped Real

def wideDecay (X : Four) : ℝ := ((1+‖X‖^2)^3)⁻¹

def wideKernel (e L R l c q K : ℝ) (j : ℕ) (χ : ℝ → ℝ)
    (X Y : Four) (p : ℝ × ℝ) : ℂ :=
  (retainedWideBand e L R l c q K p:ℂ) * (χ (p.2-center (shearB e) p.1):ℂ) *
    tubeWeight e (1/R) p.1 p.2 R j *
    gaussianKernel (shearB e) (frequency (1/R) p.1) p.2 (cartX R X) (cartY R q Y)

def WideKernelBounds (e L l c : ℝ) (j : ℕ) (χ : ℝ → ℝ) : Prop :=
  ∃ a b D : ℝ, ∃ m : ℕ, 0 < a ∧ 0 < b ∧ 0 ≤ D ∧
    ∀ (R q K : ℝ), 1 ≤ R → 0 < q → q ≤ 4*l → c/8 ≤ K → 4 ≤ R*q →
    (∃ E : ℝ, 0 ≤ E ∧ ∀ X Y : Four, ∀ p ∈ retainedQuadrant,
      ‖wideKernel e L R l c q K j χ X Y p‖ ≤ E/q^2 * wideDecay X * wideDecay Y) ∧
    ∀ X Y : Four, ‖Y‖ ≤ a ∨ b*(1+K) ≤ ‖Y‖ →
      ‖∫ p in retainedQuadrant, wideKernel e L R l c q K j χ X Y p‖ ≤
        D*(2+K)^m/(R*q)^3 * wideDecay X * wideDecay Y

theorem wideDecay_pos (X : Four) : 0 < wideDecay X := by
  unfold wideDecay
  positivity

#print axioms wideDecay_pos
end Wigner.Opposing.Tube
