module
public import OpposingLowDeletion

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

theorem zero_shell (e R q η ρ : ℝ) (j n : ℕ) (χ : ℝ → ℂ) :
    harmonicShell e j χ (fun _ => 0) R q η ρ n = fun _ _ => 0 := by
  funext U W
  simp only [harmonicShell,angularMean,harmonicFamily,resonantShell,atPhysicalG,
    zero_mul,mul_zero,intervalIntegral.integral_zero]

/-- Resonant low shell, positive output energy and small input energy.
Uniform in R, q, η, ρ and the harmonic order. The support hypotheses
are in the original scaled box, with a fixed compact mask in the
energies, z and signed g. Both central deletions are retained, so no
lower restriction on qη or λη² is needed. -/
theorem resonant_low (hp : Panel a b c d r) (e K : ℝ) :
    ∃ δ, 0 < δ ∧ ∀ (L c₀ : ℝ) (j : ℕ) (χ ζ : ℝ → ℂ) (E : Plane → ℂ) (H : VAmplitude),
      16*shearB e ≤ L → 0 < c₀ → ContDiff ℝ ∞ χ → Gate ζ →
      (∀ t, |t| ≤ 1 → ζ t = 1) → ContDiff ℝ ∞ E →
      ContDiff ℝ ∞ H → tsupport H ⊆ interiorBox a b c d ×ˢ gBand →
      ∃ C, 1 ≤ C ∧ ∀ R q η ρ : ℝ, 1 ≤ R → 0 < q → q ≤ δ → 0 < η → η ≤ δ →
        0 < ρ → ρ ≤ η → q ≤ K*η → ∀ n : ℕ,
        Bound a b (retained e c₀ L j χ ζ E H R q η ρ n) (C*(ρ/η)) := by
  obtain ⟨δ,hδ,hu⟩ := retained_bound hp e K
  refine ⟨δ,hδ,?_⟩
  intro L c₀ j χ ζ E H hl hc hχ hζ hone hE hs hsup
  have hb := shear_pos e
  have hh := ChartMask.from_support hs hsup
  obtain ⟨C,hC,ht⟩ := hu L c₀ j χ ζ E H (by linarith) hc hχ hζ hE hh
  refine ⟨C,hC,?_⟩
  intro R q η ρ hR hq hq' he he' hr hr' hk n
  rcases le_total (1/R) (q*η) with hi|hi
  · exact ht R q η ρ hR hq hq' he he' hr hr' hk hi n
  · rw [retained,deleted (s:=⟨R,q,η,1,ρ,0⟩) hb hl hR hq he hi hone hh,zero_shell]
    intro u
    unfold applyKernel
    simp only [zero_mul,integral_zero]
    refine ⟨MemLp.zero,?_⟩
    simp only [ltwo,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      integral_zero,sqrt_zero]
    positivity

end Flandrin.OpposingTemporal.Stationary.Low
