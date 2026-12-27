module
public import OpposingLowEnergyOperator

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff Flandrin.OpposingShell
open scoped ContDiff Interval Topology

variable {a b c d r e δ μ δ₀ L C S : ℝ} {s : Params} {χ : ℝ → ℂ} {H : VAmplitude}

theorem literal_support (hh : ChartMask a b c d H)
    (e c₀ L : ℝ) (j : ℕ) (χ : ℝ → ℂ) (ζ ψτ ψE : ℝ → ℝ)
    (s : Params) (n : ℕ) (hR : 1 ≤ s.R) (hq : 0 < s.q) (hr : 0 < s.rho)
    (u v : ℝ) (hne : literalBand e c₀ L j χ ζ ψτ ψE H s n u v ≠ 0) :
    v ∈ Icc (inputScale s*a) (inputScale s*b) ∧ u ∈ Icc (s.R*c) (s.R*d) := by
  have hR' := zero_lt_one.trans_le hR
  have hs : 0 < inputScale s := by unfold inputScale; positivity
  have hx : v/inputScale s ∈ Icc a b ∧ u/s.R ∈ Icc c d := by
    by_contra hn
    have hz (z g : ℝ) : H ((v/inputScale s,z,u/s.R),g) = 0 :=
      hh.outside (fun hp => hn ⟨hp.1,hp.2.2⟩) g
    exact hne (by simp [literalBand,radialBand,lowLiteralMaskDot,hz])
  simp only [mem_Icc,le_div_iff₀ hs,div_le_iff₀ hs,le_div_iff₀ hR',div_le_iff₀ hR'] at hx
  simpa only [mem_Icc,mul_comm (inputScale s),mul_comm s.R] using hx

/-- Each physical harmonic on the η ≥ Kρ branch has a genuine integral
operator. Its input window is R q² ρ² [a,b], its output window is R [c,d],
and a single operator obeys both available estimates in their overlap. -/
theorem literal_operator_low (hp : Panel a b c d r) (e : ℝ) :
    ∃ δ₀ K : ℝ, 0 < δ₀ ∧ 1 ≤ K ∧
      ∀ (N j : ℕ) (L c₀ τ₀ : ℝ) (ζ ψτ ψE : ℝ → ℝ) (χ : ℝ → ℂ) (H : VAmplitude),
        16*shearB e ≤ L → 0 < c₀ → c₀ ≤ 1 → 5*c₀ ≤ δ₀ → τ₀ ≤ 1/4 → 2*τ₀ ≤ δ₀ →
        LowPlateauDot ζ → (∀ x, τ₀ < x → ψτ x = 0) →
        ContDiff ℝ ∞ ψτ → ContDiff ℝ ∞ ψE → ContDiff ℝ ∞ χ → ChartMask a b c d H →
        ∃ C : ℝ, 1 ≤ C ∧ ∀ s : Params,
          1 ≤ s.R → 0 < s.q → 0 < s.eta → s.g ∈ gBand → 0 < s.rho → s.rho ≤ 1 →
          K*s.rho ≤ s.eta → ∀ n : ℕ, ∃ A : Operator ℝ,
          Represents (literalBand e c₀ L j χ ζ ψτ ψE H s n) A ∧
          A.comp (posOp (energyWindow a b (inputScale s))) = A ∧
          (posOp (energyWindow c d s.R)).comp A = A ∧
          (s.q ≤ 64*s.eta → ‖A‖ ≤ C*(s.rho/s.eta)) ∧
          ((s.eta ≤ s.q/64 ∨ 32*s.q ≤ s.eta) → ‖A‖ ≤ C*fastRate N s) := by
  obtain ⟨δ₀,K,hd,hK,hu⟩ := literal_physical_low hp e
  refine ⟨δ₀,K,hd,hK,?_⟩
  intro N j L c₀ τ₀ ζ ψτ ψE χ H hL hc₀ hc₁ hcδ hτ₀ hτδ hζ hτsupp hτ hE hχ hh
  obtain ⟨C,hC,hb⟩ := hu N j L c₀ τ₀ ζ ψτ ψE χ H hL hc₀ hc₁ hcδ hτ₀ hτδ hζ hτsupp hτ hE hχ hh
  refine ⟨C,hC,?_⟩
  intro s hR hq he hg hr hr' hin n
  obtain ⟨hcont,hcen,hfast⟩ := hb s hR hq he hg hr hr' n
  have hsmall : s.rho ≤ s.eta := (le_mul_of_one_le_left hr.le hK).trans hin
  let G := literalBand e c₀ L j χ ζ ψτ ψE H s n
  have hsup := literal_support hh e c₀ L j χ ζ ψτ ψE s n hR hq hr
  have hi (u v : ℝ) (hv : v ∉ Icc (inputScale s*a) (inputScale s*b)) : G u v = 0 := by
    by_contra hn
    exact hv (hsup u v hn).1
  have ho (u v : ℝ) (hu : u ∉ Icc (s.R*c) (s.R*d)) : G u v = 0 := by
    by_contra hn
    exact hu (hsup u v hn).2
  have hop : ∃ A, Represents G A := by
    rcases le_total s.q (64*s.eta) with h|h
    · exact (hcen ⟨h,hsmall⟩).operator_exists hcont hi
    · exact (hfast hin (Or.inl (by linarith))).operator_exists hcont hi
  obtain ⟨A,ha⟩ := hop
  exact ⟨A,ha,ha.window_input hi,ha.window_output ho,
    fun h => ha.norm_le (hcen ⟨h,hsmall⟩) (by positivity),
    fun h => ha.norm_le (hfast hin h) (mul_nonneg (zero_le_one.trans hC)
      (fastRate_nonneg N hR hq he hr))⟩

end Flandrin.OpposingTemporal.Stationary.Low
