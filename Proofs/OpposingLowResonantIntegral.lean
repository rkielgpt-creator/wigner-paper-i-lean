module
public import OpposingLowJoint

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

open Flandrin.OpposingCutoff Flandrin.OpposingByParts
open scoped ComplexConjugate InnerProductSpace
attribute [local instance] Measure.Subtype.measureSpace
variable {a b c d C : ℝ} {F : ℝ → ℝ → ℝ → ℂ}
attribute [local instance] interval_volume
variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {L V δ₀ e : ℝ} {s : Params} {χ : ℝ → ℂ} {H : VAmplitude} {p : Physical} {g : ℝ}

/-- After the exact angular harmonic average dθ/(2π). The two dummy
slots in Params are overwritten by the integration variables g, θ. -/
def harmonicShell (e : ℝ) (j : ℕ) (χ : ℝ → ℂ) (H : VAmplitude)
    (R q η ρ : ℝ) (n : ℕ) :=
  angularMean (harmonicFamily e j χ H n ⟨R,q,η,1,ρ,0⟩)

/-- Signed detuning integration and full normalized angular average
on a low resonant shell. The physical weights, tube cutoff, change of
variables, Gaussian, and derivatives of the resulting amplitude are
all accounted for within the proof. -/
theorem resonant_integral (hp : Panel a b c d r) (e K : ℝ) :
    ∃ δ, 0 < δ ∧ ∀ (L : ℝ) (j : ℕ) (χ : ℝ → ℂ) (H : VAmplitude),
      ContDiff ℝ ∞ χ → ChartMask a b c d H →
      ∃ C, 1 ≤ C ∧ ∀ R q η ρ : ℝ, 1 ≤ L → 1 ≤ R → 0 < q → q ≤ δ → 0 < η → η ≤ δ →
        0 < ρ → ρ ≤ η → q ≤ K*η → L/R ≤ q*η → ∀ n : ℕ,
        Bound a b (harmonicShell e j χ H R q η ρ n) (C*(ρ/η)) := by
  obtain ⟨D,hD,hs⟩ := resonant_shell hp e K
  obtain ⟨δ,μ,δ₀,V,h₀,hD',h⟩ := domain_exists hp e K hD
  refine ⟨δ₀,h₀,?_⟩
  intro L j χ H hχ hh
  obtain ⟨C,hC,hu⟩ := hs L j χ H hχ hh
  refine ⟨C,hC,?_⟩
  intro R q η ρ hL hR hq hq' he he' hr hr' hk hl n
  let s : Params := ⟨R,q,η,1,ρ,0⟩
  have hv : Shell δ₀ L s :=
    ⟨hL,hR,hq,hq',he,he',by simpa only [← mul_div_assoc,mul_one] using hl,
      by change |(1:ℝ)| ∈ Icc (1/2:ℝ) 2; norm_num,hr,hr'.trans (he'.trans h.le_one)⟩
  have hc : Scene s K := ⟨hk,hr'⟩
  exact (h.joint j n hχ hh hv hc).mean_bound isCompact_Icc
    (hh.zero_family e j n χ s) (by positivity)
    (fun θ => hu _ ((hv.angle θ).extend hD') (hc.angle θ) n)

end Flandrin.OpposingTemporal.Stationary.Low
