module
public import OpposingJoinLow
public import OpposingCompCombined

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff
open Real
open Flandrin.OpposingCutoff.Small (EnergyMask annularMask diskMask LowMask lowWeight)

/-- Uniform physical estimate on the entire retained low-frequency
piece, with no remaining assumption on the radial bands. -/
theorem retained_relative_low {e : ℝ} (he : 0 < e) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1/24 ∧
      ∀ (j : ℕ) (L c₀ l : ℝ) (χ : ℝ → ℝ),
        j ≤ 2 → 16*shearB e ≤ L → 0 < c₀ → c₀ ≤ c₁ →
        0 < l → 4*shearB e*l ≤ c₀ →
        ContDiff ℝ ∞ χ → (∀ x, χ x ∈ Icc (0:ℝ) 1) →
        tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e)) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, ∀ hM : 1 ≤ M,
          ‖block 4 e (one_div_pos.mpr (zero_lt_one.trans_le hM)) M j χ
            (retainedRelativeLow e M l L c₀)‖ ≤ C := by
  exact low_of_squares he (fun {_ _ _ _ _ _} hp hK => Comparable.combined_square hp e hK)

#check retained_relative_low
#print axioms retained_relative_low
end Flandrin.OpposingTemporal.Stationary.Low
