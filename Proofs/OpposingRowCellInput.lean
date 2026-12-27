module
public import OpposingRowCellDecay

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Real
open scoped InnerProductSpace Topology SchwartzMap ContDiff

/-- Pointwise-in-detuning exterior input for either the high shell or the intermediate interval. -/
def RowExteriorCells (e : ℝ) : Prop :=
  ∀ (high : Bool) (n j : ℕ), j ≤ 2 → ∀ {l ηmax : ℝ}, 0 < l → l ≤ 1/2 →
    0 < ηmax → ηmax ≤ l/8 → 2*shearB e*(ηmax*2) ≤ 1 → shearB e*(ηmax*2)^2 < 1 →
    ∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₀ < a₁ ∧
    ∀ {L : ℝ}, 0 < L → 4*Real.sqrt (shearB e)*2 ≤ L →
    ∀ {χ : ℝ → ℝ}, ContDiff ℝ ∞ χ →
      tsupport χ ⊆ Icc (-1/(16*shearB e)) (1/(16*shearB e)) →
    ∀ {E : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ E → (∀ p, |E p| ≤ 1) →
      (∀ U V, 0 < U → 0 < V → E (U,V) ≠ 0 → U+V ≤ a₀ ∨ a₁ ≤ U+V) →
    ∃ J : ℝ, 0 ≤ J ∧
    ∀ {R q η : ℝ}, 1 ≤ R → 1 ≤ q → q^2 ≤ R → 1 ≤ R*η → 0 < η → η ≤ ηmax →
      q*η ≤ 1 → (high = false → q = 1) →
    ∀ k : ℕ, ∀ v f : 𝓢(ℝ,ℂ),
      HasCompactSupport (v:ℝ → ℂ) → HasCompactSupport (f:ℝ → ℂ) →
      (∀ u, u ≤ 0 → v u = 0) → (∀ u, u ≤ 0 → f u = 0) →
      ‖radialBand e L R q η (if high then 1/2 else l) (if high then 2 else 2*unequalQ n)
        j k χ (if high then retainedShell else retainedIntermediate l n) E v f‖ ≤
        J/(R*q)*(‖v.toLp 2 volume‖*‖f.toLp 2 volume‖)

/-- Fixed-harmonic middle input, simultaneous for the high shell and intermediate interval. -/
def RowMiddleCells (e : ℝ) : Prop :=
  ∀ {l E₀ E₁ C₁ C₀ ρ₀ ρ εE : ℝ} (_he : 0 < e)
    (_hl : 0 < l) (_hl' : l ≤ 1/2)
    (_hE₀ : 0 < E₀) (_hE : E₀ < E₁) (_hC : C₁ < C₀)
    (_hρ₀ : 0 < ρ₀) (_hρ : ρ₀ ≤ ρ) (_hρ' : ρ < 1)
    (_hεE : 0 < εE) (_hεbound : εE ≤ (ρ^2-ρ₀^2)*E₀/(1+ρ₀^2)) (n : ℕ),
    ∃ ηmax H νmax rmax : ℝ, 0 < ηmax ∧ 0 < H ∧ H ≤ 1 ∧
      0 < νmax ∧ 0 < rmax ∧ rmax ≤ 1 ∧
      ∀ (j : ℕ) {L : ℝ} (_hL : 0 < L) (_hcap : 4*Real.sqrt (shearB e)*2 ≤ L)
        {χTube : ℝ → ℝ} (_hTube : ContDiff ℝ ∞ χTube)
        (_hTubeS : tsupport χTube ⊆ Icc (-1/(16*shearB e)) (1/(16*shearB e))),
      ∃ J : ℝ, 0 ≤ J ∧
      let E := retainedEnergyMiddle E₀ E₁ C₁ C₀ ρ εE
      (∀ {R q η : ℝ}, 1 ≤ R → 1 ≤ q → q^2 ≤ R → 0 < η → η ≤ ηmax →
        q*η ≤ H → ∀ k : ℕ, ∀ v f : 𝓢(ℝ,ℂ),
          HasCompactSupport (v:ℝ → ℂ) → HasCompactSupport (f:ℝ → ℂ) →
          ‖radialBand e L R q η (1/2) 2 j k χTube retainedShell E v f‖ ≤
          (3*(Real.pi*(q^((j:ℝ)/2)/q^2)*
            (J*Real.sqrt q*rowModeDecay νmax rmax q (R*q^2*η) (k+1)))) *
              (‖v.toLp 2 volume‖*‖f.toLp 2 volume‖)) ∧
      (∀ {R η : ℝ}, 1 ≤ R → 0 < η → η ≤ ηmax → η ≤ H →
        ∀ k : ℕ, ∀ v f : 𝓢(ℝ,ℂ),
          HasCompactSupport (v:ℝ → ℂ) → HasCompactSupport (f:ℝ → ℂ) →
          ‖radialBand e L R 1 η l (2*unequalQ n) j k χTube (retainedIntermediate l n) E v f‖ ≤
          (3*(Real.pi*(J*rowModeDecay νmax rmax 1 (R*η) (k+1)))) *
            (‖v.toLp 2 volume‖*‖f.toLp 2 volume‖))

#print axioms RowExteriorCells
#print axioms RowMiddleCells
end Wigner.Opposing.Tube
