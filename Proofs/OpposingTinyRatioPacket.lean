module
public import OpposingTinyRatioReciprocal

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff Interval
open Real
open Flandrin.OpposingByParts
namespace TinyRatio
attribute [local instance] Measure.Subtype.measureSpace


variable {ι : Type} {β a b c d r δ μ A ε η T : ℝ}

theorem refined_packet (h : Chart β a b c d r δ μ A)
    {f : ι → Params} {H : ι → Amp}
    (hv : ∀ i, Valid δ (f i)) (hc : Cutoffs a b c d H)
    (hd : Data h.setup (fun i => (f i).rho) (fun i => (f i).alphaZ β)
      (fun i => (f i).gammaZ β) (fun i => (f i).field) ε η)
    (hg : Scaled h.setup (fun i => (f i).rho) (fun i => (f i).field) η T) :
    ∃ C, 0 ≤ C ∧ ∀ i, Bound a b
      (original (1/2) 2 (f i).lambda (f i).rho
        (temporalPhase ((f i).alphaZ β) ((f i).gammaZ β) (f i).field (f i).rho)
        (H i)) C := by
  obtain ⟨B,hB⟩ := hc.amplitude
  obtain ⟨K,J,he⟩ := hd.both hg B
  refine ⟨max 0 J,le_max_left _ _,?_⟩
  intro i u
  have hP := (hB i).packet (L:=(f i).lambda) h.panel.input h.panel.output
    (by norm_num : (1/2:ℝ) ≤ 2) le_rfl
    (by rw [one_pow]; exact (hv i).lambda) (hv i).radial (hv i).small
  obtain ⟨hm,_,hh⟩ := he i _ _ _ hP u
  rw [sqrt_one,mul_one] at hh
  exact ⟨hm,hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

#print axioms refined_packet

end TinyRatio
end Flandrin.OpposingTemporal.Stationary.Low
