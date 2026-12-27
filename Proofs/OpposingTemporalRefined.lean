module
public import OpposingTemporalFrequency

@[expose] public section

/-!
Second bound of Lemma 6.2 under physical differential inequalities in a
moving frame. The leading amplitude is constructed internally as the exact
centered integral. All of its derivative bounds follow from the stationary
estimate. There is no assumption about an oscillatory integral.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open Flandrin.OpposingCutoff Flandrin.OpposingByParts
open scoped Interval
attribute [local instance] Measure.Subtype.measureSpace

variable {a b c d z₀ z₁ R D C L p ρ K B G m N : ℝ}
    {Θ : ℝ → ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ → ℂ}
    {y : ℝ → ℝ → Plane} {Ψ q u v : ℝ → ℝ → ℝ}

def refinedCost (a b c d z₀ z₁ R D C K B G m N : ℝ) :=
  (profileCost a b R * tailCost c d z₀ z₁ D C +
    √(oscCost a b m N (4*(movingCost K B C G)^2)*π)) / √(2*π)

theorem direct_refined (h : Physical a b c d z₀ z₁ R D C L p ρ Θ H)
    (hK : 0 ≤ K) (hB : 1 ≤ B) (hG : 0 ≤ G) (hm : 0 < m) (hN : 0 ≤ N)
    (hf : ∀ x ∈ band R, ∃ U V Q T,
      Frame a b (box c d z₀ z₁) p K B C G (phi Θ x) (entry H) (y x) (Ψ x) U V Q T)
    (hj : ∀ x ∈ band R, phaseJet a b (Ψ x) (q x) (u x) (v x))
    (hΨ : ∀ x ∈ band R, ∀ x' ∈ band R, mixed a b m N ρ x x' q u v)
    (f : energy a b) :
    MemLp (applyKernel (original z₀ z₁ L ρ Θ H) f) 2 ∧
    ltwo (applyKernel (original z₀ z₁ L ρ Θ H) f) ≤
      refinedCost a b c d z₀ z₁ R D C K B G m N * √p * ‖f‖ := by
  have hA (x : ℝ) (hx : x ∈ band R) :
      amplitude a b (movingCost K B C G) p (retained R L Θ H y Ψ x) := by
    obtain ⟨U,V,Q,T,hF⟩ := hf x hx
    exact amplitude_scaled (hF.amplitude h.scale h.large hK hB h.amp hG
      (box.compact _ _ _ _)) (taper.norm R x)
  obtain ⟨hc,herror⟩ := h.complement (retained.identity h hf)
  exact h.transfer f (expansion_refined h.input h.frequency h.tail_nonneg h.scale h.large
    h.energyPos h.energyLe hm hN (show IsCompact (band R) from isCompact_Icc)
    (fun _ hx w _ => retained.vanish hx w)
    (transformed_continuous h.continuousPhase h.continuousAmp) hc hj hΨ hA herror f)

#print axioms direct_refined
end Flandrin.OpposingTemporal.Stationary
