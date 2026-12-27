module
public import OpposingTemporalLocalUniform
public import OpposingTemporalLocalCoefficients

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Local
open MeasureTheory Real Set Filter
open scoped ContDiff Interval Topology

/-!
Lemma 6.2 for a family of phases on fixed open collars. No continuity,
growth, or support is asked of the original coefficients outside those
collars. The conclusion uses the original integral, with both constants
uniform in the family index and the packet.
-/
open Flandrin.OpposingCutoff Flandrin.OpposingByParts
attribute [local instance] Measure.Subtype.measureSpace

variable {a b c d z₀ z₁ r μ A ε η T : ℝ} {ι : Type}
  {q : Setup a b c d z₀ z₁ r μ A} {ρ : ι → ℝ} {α γ : ι → ℝ → ℝ} {φ : ι → ℝ → ℝ → ℝ}

namespace Data

variable (h : Data q ρ α γ φ ε η)
include h

/-- The jet and geometry tests of the global theorem now follow from
the local data, with a single set of constants for every index. -/
theorem phaseBounds (g : Scaled q ρ φ η T) :
    ∃ N B G D, ∀ i,
    PhaseBounds a b c d z₀ z₁ (-q.extent) q.extent (z₀-q.shift ε) (z₁+q.shift ε)
      μ (q.M η) (q.cost*ε) (q.cost*T) (q.R ε) N B G D (ρ i)
      (q.timeExt (α i)) (q.timeExt (γ i)) (q.fieldExt (φ i)) := by
  obtain ⟨N,hN,ho⟩ := h.output
  obtain ⟨B,hB,hb⟩ := h.regular 8
  obtain ⟨G,hG,hg⟩ := h.raw (-q.extent) q.extent (z₀-q.shift ε) (z₁+q.shift ε) 8
  obtain ⟨D,hD,hd⟩ := h.scalar g (z₀-q.shift ε) (z₁+q.shift ε)
  exact ⟨N,B,G,D,fun i => ⟨h.rectangle g i,q.R_one h.phase_nn,hN,hB,hG,hD,
    ho i,hb i,hg i,fun z hz t _ => hd i z hz t⟩⟩

theorem kernel_eq {i : ι} {C L p : ℝ} {H : ℝ → ℝ → ℝ → ℂ}
    (hp : Packet a b c d z₀ z₁ C L p (ρ i) H) :
    original z₀ z₁ L (ρ i) (temporalPhase (α i) (γ i) (φ i) (ρ i)) H =
    original z₀ z₁ L (ρ i) (temporalPhase (q.timeExt (α i)) (q.timeExt (γ i))
      (q.fieldExt (φ i)) (ρ i)) H := by
  funext t w
  unfold original
  congr 1
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le q.time] at hz
  by_cases hh : H z w t = 0
  · simp only [hh,zero_mul]
  · have hs := hp.support.subset (subset_tsupport _ (show
        (w,z,t) ∈ Function.support (Function.uncurry (entry H)) from hh))
    simp only [temporalPhase,h.extendsA i hz,h.extendsC i hz,
      extendsF q φ i (Ioo_subset_Icc_self hs.1) hs.2.2]

/-- The rough estimate does not use the scaled or mixed test. -/
theorem first (C : ℝ) :
    ∃ K, ∀ i, ∀ (p L : ℝ) (H : ℝ → ℝ → ℝ → ℂ),
      Packet a b c d z₀ z₁ C L p (ρ i) H →
      ∀ f : energy a b,
        MemLp (applyKernel (original z₀ z₁ L (ρ i)
          (temporalPhase (α i) (γ i) (φ i) (ρ i)) H) f) 2 ∧
        ltwo (applyKernel (original z₀ z₁ L (ρ i)
          (temporalPhase (α i) (γ i) (φ i) (ρ i)) H) f) ≤ K * (√L*ρ i) * ‖f‖ := by
  obtain ⟨N,hN,ho⟩ := h.output
  obtain ⟨B,hB,hb⟩ := h.regular 4
  refine ⟨roughCost a b c d z₀ z₁ (q.R ε) N C μ (q.M η) (q.cost*ε) B,?_⟩
  intro i p L H hp
  rw [h.kernel_eq hp]
  refine first_uniform (h.physical_data i) (q.R_one h.phase_nn) hN hB ?_ (hb i) hp
  intro w hw z hz
  rw [uIcc_of_le q.time] at hz
  exact ⟨_,_,_,output_phase (h.smoothF i) _ _ _ _ _ _ _,
    fun t ht => ho i w hw z hz t (by rwa [uIcc_of_le q.output] at ht)⟩

/-- Both estimates, including the refined small-curvature regime. -/
theorem both (g : Scaled q ρ φ η T) (C : ℝ) :
    ∃ K J, ∀ i, ∀ (p L : ℝ) (H : ℝ → ℝ → ℝ → ℂ),
      Packet a b c d z₀ z₁ C L p (ρ i) H →
      estimates a b z₀ z₁ L p (ρ i) K J (temporalPhase (α i) (γ i) (φ i) (ρ i)) H := by
  obtain ⟨N,B,G,D,hf⟩ := h.phaseBounds g
  obtain ⟨K,J,hb⟩ := temporal a b c d z₀ z₁ (-q.extent) q.extent
    (z₀-q.shift ε) (z₁+q.shift ε) μ (q.M η) (q.cost*ε) (q.cost*T) (q.R ε) N C B G D
  refine ⟨K,J,fun i p L H hp => ?_⟩
  unfold estimates
  rw [h.kernel_eq hp]
  exact hb _ _ _ _ _ _ _ (hf i) hp

/-- At unit scale there are no additional hypotheses. -/
theorem unit_both (hu : ∀ i, ρ i = 1) (C : ℝ) :
    ∃ K J, ∀ i, ∀ (p L : ℝ) (H : ℝ → ℝ → ℝ → ℂ),
      Packet a b c d z₀ z₁ C L p (ρ i) H →
      estimates a b z₀ z₁ L p (ρ i) K J (temporalPhase (α i) (γ i) (φ i) (ρ i)) H :=
  h.both (h.unit hu) C

#print axioms first
#print axioms both
#print axioms unit_both

end Data

end Flandrin.OpposingTemporal.Stationary.Local
