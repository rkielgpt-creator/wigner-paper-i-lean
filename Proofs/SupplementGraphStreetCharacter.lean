module
public import SupplementGraphStreetCoordinate

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV Set InverseCutoff
open scoped Topology Matrix.Norms.Operator ENNReal

variable {d : ℕ}

variable {G E P : Type*} [MeasurableSpace G] [MeasurableSpace E] [MeasurableSpace P]
  [Mul G] [Add E] {μ : Measure G} {ν : Measure E} {τ : Measure P}
  {S T : Set G} {B D : Set E} {g : P → G} {ξ : P → E} {K : P → ℂ} {L : ℝ}

theorem StreetEstimate.character [SFinite μ] [SFinite ν]
    (h : StreetEstimate μ ν S T B D τ g ξ K L)
    (hB : MeasurableSet B) (hD : MeasurableSet D)
    (h₀ : ν B ≠ 0) (hb : ν B ≠ ∞) (hd : ν D ≠ ∞)
    (χ : E → ℂ) (hc : Measurable χ) (hm : ∀ x y, χ (x+y) = χ x * χ y)
    (hn : ∀ x, ‖χ x‖ = 1) (ht : ∀ u ∈ B, ∀ t, K t ≠ 0 → u + ξ t ∈ D)
    (f : G → ℂ) (hf : Measurable f) (hs : Function.support f ⊆ T)
    (hi : localL2MassDot (μ.restrict T) f ≠ ∞) :
    localL2MassDot (μ.restrict S) (localScalarTranslationDot τ g (fun t => K t * χ (ξ t)) f) ≤
      ENNReal.ofReal ((coordinateCost L (ν B) (ν D))^2) * localL2MassDot (μ.restrict T) f := by
  let F : G × E → ℂ := fun p => D.indicator χ p.2 * f p.1
  have hF : Measurable F :=
    ((hc.indicator hD).comp measurable_snd).mul (hf.comp measurable_fst)
  have hS : Function.support F ⊆ T ×ˢ D := by
    intro z hz
    refine ⟨hs (show f z.1 ≠ 0 from fun he => hz (by simp [F,he])),?_⟩
    exact by_contra fun he => hz (by simp [F,he])
  have h₁ := window_mass (μ.restrict T) ν hD hd (F := F) (f := f)
    (fun z hz => by unfold F; rw [indicator_of_mem hz,norm_mul,hn,one_mul])
  have h₂ := window_mass (μ.restrict S) ν hB hb (F := streetShift τ g ξ K F)
    (f := localScalarTranslationDot τ g (fun t => K t * χ (ξ t)) f)
    (fun z hz => by
      unfold F
      rw [street_shift_character χ hm f ht z hz,norm_mul,hn,one_mul])
  have hh := h F hF hS (by rw [h₁];exact ENNReal.mul_ne_top hi hd)
  rw [h₂,h₁] at hh
  apply (ENNReal.mul_le_mul_iff_left h₀ hb).mp
  rw [mul_right_comm,coordinate_cost h₀ hb hd,mul_assoc,mul_comm (ν D)]
  exact hh

#print axioms StreetEstimate.character
end Flandrin.Graph
