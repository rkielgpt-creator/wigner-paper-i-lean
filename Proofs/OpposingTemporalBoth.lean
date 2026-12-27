module
public import OpposingTemporalPacket

@[expose] public section

/-!
Lemma 6.2 on the two original energy variables. Both estimates hold for
the same kernel. The constants appearing in the quantitative version use
only the rectangle and uniform physical derivative bounds.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open Flandrin.OpposingCutoff Flandrin.OpposingByParts
open scoped ContDiff Interval
attribute [local instance] Measure.Subtype.measureSpace

variable {a b c d z₀ z₁ c' d' z₀' z₁' μ M ε N D C B G T R p L ρ : ℝ}
    {α γ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ → ℂ}

def roughCost (a b c d z₀ z₁ R N C μ M ε B : ℝ) :=
  (profileCost a b R * (tailCost c d z₀ z₁ N C +
    stationaryCost (1+2*inverseCost μ M ε) B 4*C) / √(2*π))

def estimates (a b z₀ z₁ L p ρ K J : ℝ) (Θ : ℝ → ℝ → ℝ → ℝ) (H : ℝ → ℝ → ℝ → ℂ) :=
  ∀ f : energy a b,
    MemLp (applyKernel (original z₀ z₁ L ρ Θ H) f) 2 ∧
    ltwo (applyKernel (original z₀ z₁ L ρ Θ H) f) ≤ K * (√L*ρ) * ‖f‖ ∧
    ltwo (applyKernel (original z₀ z₁ L ρ Θ H) f) ≤ J * √p * ‖f‖

theorem Packet.jet4 (hp : Packet a b c d z₀ z₁ C L p ρ H)
    (w : ℝ) (hw : w ∈ Icc a b) : Jet (box c d z₀ z₁) p 4 C (entry H w) :=
  ((hp.derivatives w (by rwa [uIcc_of_le hp.input])).jet hp.smooth).restrict.restrict.restrict.restrict

theorem regular4 {S : Set Plane} {P : Plane → ℝ} (h : regular S B 8 P) :
    regular S B 4 P :=
  ⟨h.1,fun i => (h.2 i).restrict.restrict.restrict.restrict⟩

theorem both_uniform
    (hr : Rectangle a b c d z₀ z₁ c' d' z₀' z₁' μ M ε T R ρ α γ φ)
    (hp : Packet a b c d z₀ z₁ C L p ρ H)
    (hR : 1 ≤ R) (hN : 0 ≤ N) (ho : outputBounds α φ a b c d z₀ z₁ R N)
    (hB : 1 ≤ B) (hG : 0 ≤ G) (hd : 0 ≤ D)
    (hb : ∀ z ∈ Icc z₀' z₁', ∀ w ∈ [[a,b]], graphBounds α γ φ ρ D z w)
    (hg : ∀ x ∈ band R, ∀ w ∈ [[a,b]], regular (box c d z₀ z₁) B 8 (physical α γ φ ρ x w))
    (hF : ∀ x ∈ band R, ∀ w ∈ [[a,b]],
      Ordinary (box c' d' z₀' z₁') 1 w 8 G (rawPhase α γ φ ρ x)) :
    estimates a b z₀ z₁ L p ρ (roughCost a b c d z₀ z₁ R N C μ M ε B)
      (uniformCost a b c d z₀ z₁ R N C μ M ε B G D) (temporalPhase α γ φ ρ) H := by
  have h := hp.structured hr.model hR hN ho
  intro f
  have href := temporal_rectangle hr h hp.smooth hp.support.subset hp.derivatives
    hB hG hd hb hg hF f
  have hj (x : ℝ) (hx : |x| ≤ R) (w : ℝ) (hw : w ∈ Icc a b) :
      regular (box c d z₀ z₁) B 4 (physical α γ φ ρ x w) :=
    regular4 (hg x (abs_le.mp (by linarith only [hx])) w (by rwa [uIcc_of_le hp.input]))
  have hs (x : ℝ) (_hx : |x| ≤ R) (w : ℝ) (hw : w ∈ Icc a b) :
      separation (box c d z₀ z₁) (inverseCost μ M ε) (physical α γ φ ρ x w) := by
    have hw' : w ∈ [[a,b]] := by rwa [uIcc_of_le hp.input]
    have he := (hr.model.hessian (hr.zz w hw') (hr.tt w hw') x).separates
      hr.model.pos hr.curvature_nn hr.phase_nn hr.small
    exact fun z hz y hy => he z (hr.inclusion hz) y (hr.inclusion hy)
  have hcr := direct_crude h
    (inverseCost.nonneg hr.model.pos hr.curvature_nn hr.phase_nn hr.small) hB hj hs hp.jet4 f
  exact ⟨hcr.1,hcr.2,href.2⟩

theorem both_fixed
    (hr : Rectangle a b c d z₀ z₁ c' d' z₀' z₁' μ M ε T R ρ α γ φ)
    (hR : 1 ≤ R) (hN : 0 ≤ N) (ho : outputBounds α φ a b c d z₀ z₁ R N) (C : ℝ) :
    ∃ K J, ∀ (p L : ℝ) (H : ℝ → ℝ → ℝ → ℂ), Packet a b c d z₀ z₁ C L p ρ H →
      estimates a b z₀ z₁ L p ρ K J (temporalPhase α γ φ ρ) H := by
  obtain ⟨B,hB,hg⟩ := hr.model.regular_exists (box.compact c d z₀ z₁) R a b 8
  obtain ⟨G,hG,hF⟩ := hr.model.raw_parametric.ordinary R a b (box.compact c' d' z₀' z₁') 8
  obtain ⟨D,hD,hb⟩ := hr.model.graph_bounds_exist a b z₀' z₁'
  exact ⟨_,_,fun _ _ _ hp =>
    both_uniform hr hp hR hN ho hB (zero_le_one.trans hG) hD hb hg hF⟩

#print axioms both_uniform
#print axioms both_fixed
end Flandrin.OpposingTemporal.Stationary
