module
public import OpposingWideKernel
public import OpposingWideSetup
public import OpposingWideAbsorption
public import OpposingWideBox

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Wide
open MeasureTheory Set Flandrin.OpposingCutoff.Small
open scoped Real

def NormalizedBounds (e L l c : ℝ) (j : ℕ) (χ : ℝ → ℝ) : Prop :=
  ∃ D : ℝ, ∃ m : ℕ, 0 ≤ D ∧
    ∀ {R q K : ℝ}, Setup e L c R q K → ∀ X Y : Four,
    let F := fun p : ℝ × ℝ => retainedQuadrant.indicator
      (wideKernel e L R l c q K j χ X Y) (q*p.1,2+K*q*p.2)
    Window F ∧
    (∀ p, ‖F p‖ ≤ D*(2+K)^m / q^2 * weight X * weight Y) ∧
    (‖Y‖ ≤ hole (c/8)/2 ∨ (2*edge (shearB e))*(1+K) ≤ ‖Y‖ →
      ∀ {l' u' : ℝ}, Band l' u' →
      ‖∫ p in Icc (3/8:ℝ) 3 ×ˢ Icc l' u', F p‖ ≤
        D*(2+K)^m/q^2/(R*q)^3 * weight X * weight Y)

theorem setup_from_scales {e L c R l q K : ℝ}
    (hL : 1 ≤ L) (hc : 0 < c) (hc' : c ≤ 1/24) (hsmall : 4*shearB e*l ≤ c)
    (hR : 1 ≤ R) (hq : 0 < q) (hq' : q ≤ 4*l) (hK : c/8 ≤ K) (hlarge : 4 ≤ R*q) :
    Setup e L c R q K := by
  have h : 0 ≤ shearB e := by unfold shearB; positivity
  exact ⟨hL,hc,hc',hR,hq,by linarith only [hsmall,mul_le_mul_of_nonneg_left hq' h],hK,hlarge⟩

#print axioms setup_from_scales
end Wigner.Opposing.Tube.Wide
