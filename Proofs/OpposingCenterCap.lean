module
public import OpposingCenterSeries
public import WignerCenterHighAnalysisAstra

@[expose] public section
noncomputable section
namespace Flandrin.OpposingCenter.Pure
open MeasureTheory Set Real InverseCutoff OpposingGlobal Wigner.Opposing.Tube

theorem physical_center_cap {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {σ R δ : ℝ} {j : ℕ} {χ : ℝ → ℝ},
    ∀ hσ : 0 < σ, σ ≤ 1 → σ*R=1 →
    δ ≤ 1/(16*shearB ε) → j ≤ 2 → Continuous χ →
    (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) → (∀ x, δ < |x| → χ x = 0) →
    ∀ m : ℝ × ℝ → ℂ, Measurable m → (∀ p, ‖m p‖ ≤ 1) → ∀ N : ℕ,
    ‖∫ p in strip (shearB ε) σ L σ (2^N), m p • tubeWeightedAction
      (globalShearFamily 4 ε hσ) ε σ R j χ p‖ ≤ M := by
  obtain ⟨C,hC,hs⟩ := physical_high_uniform ε L
  obtain ⟨A,hA,hlo⟩ := physical_center_low hε hL
  let B := 2*L*(fixedTubeWeightConstant ε 1 1 * (2*C))
  have hw := fixedTubeWeightConstant_nonneg ε 1 1
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨A+2*B,by positivity,?_⟩
  intro σ R δ j χ hσ hσ1 hσR hδ hj hχ hb hz m hm hmb N
  have hi := weightedPhysicalTube_integrable_four (R:=R) χ hε hσ hσ1 hδ hj hχ hb hz
  refine strip_dyadic (masked_int hi hm hmb) hσ1 hB
    (hlo hσ hσ1 hσR hδ hj hχ hb hz m hm hmb) ?_ N
  intro q hq
  have hdy (τ : ℝ) (ht : τ ∈ Icc q (2*q)) : q ≤ 1+|τ| :=
    (ht.1.trans (le_abs_self τ)).trans (le_add_of_nonneg_left zero_le_one)
  refine (weighted_center_strip hε hσ hσ1 hσR hL hδ hj hχ hb hz hm hmb
    (zero_lt_one.trans_le hq) hdy hC (fun h hh => hs σ hσ hσ1 h hh q hq)).trans_eq ?_
  unfold B
  ring

#print axioms physical_center_cap
end Flandrin.OpposingCenter.Pure
