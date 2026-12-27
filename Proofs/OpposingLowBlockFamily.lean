module
public import OpposingLowShellSynthesis

@[expose] public section

/-! Physical operators for the first small-input summation range.
N=1 suffices to sum the two separated ratios. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell
open scoped ContDiff Interval Topology

variable {a b c d r K C : ℝ} {s : Params}

structure LargeDetuning (K : ℝ) (s : Params) : Prop where
  R : 1 ≤ s.R
  q : 0 < s.q
  eta : 0 < s.eta
  g : s.g ∈ gBand
  rho : 0 < s.rho
  small : s.rho ≤ 1
  ratio : K*s.rho ≤ s.eta

/-- Physical shell data sufficient for the two q-summations. -/
structure EnergyBlocks (a b K C : ℝ) (A : Params → ℕ → Operator ℝ) : Prop where
  positive : 0 < a
  bound : 1 ≤ C
  input : ∀ s, LargeDetuning K s → ∀ n, (A s n).comp (posOp (energyWindow a b (inputScale s))) = A s n
  middle : ∀ s, LargeDetuning K s → ∀ n, s.q ≤ 64*s.eta → ‖A s n‖ ≤ C*(s.rho/s.eta)
  tail : ∀ s, LargeDetuning K s → ∀ n, (s.eta ≤ s.q/64 ∨ 32*s.q ≤ s.eta) → ‖A s n‖ ≤ C*fastRate 1 s

theorem literal_energy_blocks (hp : Panel a b c d r) (e : ℝ) :
    ∃ δ₀ K : ℝ, 0 < δ₀ ∧ 1 ≤ K ∧
      ∀ (j : ℕ) (L c₀ τ₀ : ℝ) (ζ ψτ ψE : ℝ → ℝ) (χ : ℝ → ℂ) (H : VAmplitude),
        16*shearB e ≤ L → 0 < c₀ → c₀ ≤ 1 → 5*c₀ ≤ δ₀ → τ₀ ≤ 1/4 → 2*τ₀ ≤ δ₀ →
        LowPlateauDot ζ → (∀ x, τ₀ < x → ψτ x = 0) →
        ContDiff ℝ ∞ ψτ → ContDiff ℝ ∞ ψE → ContDiff ℝ ∞ χ → ChartMask a b c d H →
        ∃ C : ℝ, ∃ A : Params → ℕ → Operator ℝ,
          EnergyBlocks a b K C A ∧ ∀ s, LargeDetuning K s → ∀ n,
          Represents (literalBand e c₀ L j χ ζ ψτ ψE H s n) (A s n) ∧
          (posOp (energyWindow c d s.R)).comp (A s n) = A s n := by
  classical
  obtain ⟨δ₀,K,hd,hK,hu⟩ := literal_operator_low hp e
  refine ⟨δ₀,K,hd,hK,?_⟩
  intro j L c₀ τ₀ ζ ψτ ψE χ H hL hc₀ hc₁ hcδ hτ₀ hτδ hζ hτsupp hτ hE hχ hh
  obtain ⟨C,hC,hb⟩ := hu 1 j L c₀ τ₀ ζ ψτ ψE χ H hL hc₀ hc₁ hcδ hτ₀ hτδ hζ hτsupp hτ hE hχ hh
  have h (s : Params) (hs : LargeDetuning K s) (n : ℕ) := hb s hs.R hs.q hs.eta hs.g hs.rho
    hs.small hs.ratio n
  let A (s : Params) (n : ℕ) : Operator ℝ := if hs : LargeDetuning K s then (h s hs n).choose else 0
  have ha (s : Params) (hs : LargeDetuning K s) (n : ℕ) :
      Represents (literalBand e c₀ L j χ ζ ψτ ψE H s n) (A s n) ∧
      (A s n).comp (posOp (energyWindow a b (inputScale s))) = A s n ∧
      (posOp (energyWindow c d s.R)).comp (A s n) = A s n ∧
      (s.q ≤ 64*s.eta → ‖A s n‖ ≤ C*(s.rho/s.eta)) ∧
      ((s.eta ≤ s.q/64 ∨ 32*s.q ≤ s.eta) → ‖A s n‖ ≤ C*fastRate 1 s) := by
    simpa only [A,dite_eq_left hs] using (h s hs n).choose_spec
  exact ⟨C,A,⟨hp.margin.trans hp.left,hC,fun s hs n => (ha s hs n).2.1,
    fun s hs n => (ha s hs n).2.2.2.1,fun s hs n => (ha s hs n).2.2.2.2⟩,
    fun s hs n => ⟨(ha s hs n).1,(ha s hs n).2.2.1⟩⟩

end Flandrin.OpposingTemporal.Stationary.Low
