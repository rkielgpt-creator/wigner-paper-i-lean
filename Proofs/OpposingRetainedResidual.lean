module
public import OpposingRetainedSubtraction
public import OpposingRetainedTotal

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory Flandrin.OpposingGlobal

/-- The two parts left after the unequal rows are removed. The first
is the shell exterior and the second is the middle energy panel. -/
def retainedEnergyResidual (E₀ E₁ C₁ C₀ ρ ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1-retainedEnergyShell E₀ E₁ C₁ C₀ p) + retainedEnergyMiddle E₀ E₁ C₁ C₀ ρ ε p

theorem retained_energy_residual_eq (E₀ E₁ C₁ C₀ ρ ε : ℝ) :
    retainedEnergyResidual E₀ E₁ C₁ C₀ ρ ε =
      (fun _ => 1) - retainedRatioPanel E₀ ρ true ε E₁ C₁ C₀ -
        retainedRatioPanel E₀ ρ false ε E₁ C₁ C₀ := by
  funext p
  simp only [retainedEnergyResidual,retainedEnergyMiddle,retainedRatioPanel,
    Pi.sub_apply,ite_true,Bool.false_eq_true,ite_false]
  ring

theorem retained_ratio_abs (E₀ E₁ C₁ C₀ ρ ε : ℝ) (left : Bool) (p : ℝ × ℝ) :
    |retainedRatioPanel E₀ ρ left ε E₁ C₁ C₀ p| ≤ 1 := by
  have h (x : ℝ) : |Real.smoothTransition x| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg x)]
    exact Real.smoothTransition.le_one _
  unfold retainedRatioPanel retainedEnergyShell retainedEnergyRatio
  rw [abs_mul,abs_mul]
  refine (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ?_).trans
    ((mul_le_of_le_one_right (abs_nonneg _) (h _)).trans (h _))
  split <;> exact h _

theorem retained_selection_unique {e L R l : ℝ} {j n N K : ℕ} {χ : ℝ → ℝ} {E : ℝ × ℝ → ℝ}
    {S T : PhysOp 4} (hS : RetainedSelectionRealization e L R l j χ n N K E S)
    (hT : RetainedSelectionRealization e L R l j χ n N K E T) : S = T :=
  RetainedWeylRealization.unique hS hT

theorem retained_selection_residual {e L R l E₀ E₁ C₁ C₀ ρ ε : ℝ} {j n N K : ℕ}
    (he : 0 < e) (hR : 1 ≤ R) (hl : 0 < l) (hl' : l ≤ 1/2)
    (hs : RetainedScales n R N K) {χ : ℝ → ℝ} (hχ : Continuous χ) (hχs : HasCompactSupport χ)
    (hi : Integrable (retainedAction e R hR j χ) volume) {S T : PhysOp 4}
    (hS : RetainedSelectionRealization e L R l j χ n N K
      (retainedRatioPanel E₀ ρ true ε E₁ C₁ C₀) S)
    (hT : RetainedSelectionRealization e L R l j χ n N K
      (retainedRatioPanel E₀ ρ false ε E₁ C₁ C₀) T) :
    RetainedSelectionRealization e L R l j χ n N K (retainedEnergyResidual E₀ E₁ C₁ C₀ ρ ε)
      (retainedIntegral (retainedAction e R hR j χ) (retainedFar e L R l N K) - S - T) := by
  have hR0 := zero_lt_one.trans_le hR
  have h₀ := retained_far_realization (L:=L) hl hl' hs hi
  have h₁ := retained_selection_sub he hR0 hl hχ hχs continuous_const
    (retainedRatioPanel_continuous _ _ _ _ _ _ _) (B:=1) (fun _ => by simp)
    (retained_ratio_abs _ _ _ _ _ _ _) h₀ hS
  rw [retained_energy_residual_eq]
  refine retained_selection_sub he hR0 hl hχ hχs
    (continuous_const.sub (retainedRatioPanel_continuous _ _ _ _ _ _ _))
    (retainedRatioPanel_continuous _ _ _ _ _ _ _) (B:=1+1) ?_
    (retained_ratio_abs _ _ _ _ _ _ _) h₁ hT
  intro p
  exact (abs_sub _ _).trans (add_le_add (by simp) (retained_ratio_abs _ _ _ _ _ _ _ p))

#print axioms retained_energy_residual_eq
#print axioms retained_ratio_abs
#print axioms retained_selection_unique
#print axioms retained_selection_residual
end Wigner.Opposing.Tube
