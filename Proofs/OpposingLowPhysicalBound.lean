module
public import OpposingLowEnergyChart

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

attribute [local instance] Measure.Subtype.measureSpace
attribute [local instance] interval_volume
open Flandrin.OpposingCutoff Flandrin.OpposingByParts
variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {L V δ₀ e : ℝ} {s : Params} {χ : ℝ → ℂ} {H : VAmplitude} {p : Physical} {g : ℝ}

variable {J : ι → VAmplitude} {f : ι → Params}

variable {ζ : ℝ → ℂ} {E : Plane → ℂ} {c₀ : ℝ}

/-- The resonant bound on all L² energy inputs in physical coordinates.
The scaled kernels vanish outside positive energy shells, so functions
on the positive half-line can equivalently be extended by zero. -/
theorem physical_low (hp : Panel a b c d r) (e K : ℝ) :
    ∃ δ, 0 < δ ∧ ∀ (L c₀ : ℝ) (j : ℕ) (χ ζ : ℝ → ℂ) (E : Plane → ℂ) (H : VAmplitude),
      16*shearB e ≤ L → 0 < c₀ → ContDiff ℝ ∞ χ → Gate ζ →
      (∀ t, |t| ≤ 1 → ζ t = 1) → ContDiff ℝ ∞ E →
      ContDiff ℝ ∞ H → tsupport H ⊆ interiorBox a b c d ×ˢ gBand →
      ∃ C, 1 ≤ C ∧ ∀ R q η ρ : ℝ, 1 ≤ R → 0 < q → q ≤ δ → 0 < η → η ≤ δ →
        0 < ρ → ρ ≤ η → q ≤ K*η → ∀ n : ℕ,
        WholeBound (physicalBand e c₀ L j χ ζ E H R q η ρ n) (C*(ρ/η)) := by
  obtain ⟨δ,hδ,hb⟩ := radial_low hp e K
  refine ⟨δ,hδ,?_⟩
  intro L c₀ j χ ζ E H hl hc hχ hζ hone hE hs hsup
  obtain ⟨C,hC,hu⟩ := hb L c₀ j χ ζ E H hl hc hχ hζ hone hE hs hsup
  refine ⟨C,hC,?_⟩
  intro R q η ρ hR hq hq' he he' hr hr' hk n
  let s : Params := ⟨R,q,η,1,ρ,0⟩
  have hh := ChartMask.from_support hs hsup
  have ha := (hu R q η ρ hR hq hq' he he' hr hr' hk n).whole (by positivity)
    (radial_zero_input hh e c₀ L j n χ ζ E R q η ρ)
  have hR' : 0 < s.R := zero_lt_one.trans_le hR
  have hi : 0 < inputScale s := by change 0 < R*q^2*ρ^2; positivity
  exact ha.rescale hR' hi (radial_chart hR' hq hr e j n χ _)

end Flandrin.OpposingTemporal.Stationary.Low
