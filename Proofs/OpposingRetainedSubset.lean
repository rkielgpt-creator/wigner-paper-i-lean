module
public import OpposingRetainedConclusion
public import OpposingExteriorSeries

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory Flandrin.OpposingGlobal
open scoped InnerProductSpace SchwartzMap

/-- Finite, possibly sparse, subsets in both retained ranges. -/
def RetainedSubsetRealization (e L R l : ℝ) (j : ℕ) (χ : ℝ → ℝ) (n : ℕ)
    (s t : Finset ℕ) (w : ℕ → Finset ℕ) (E : ℝ × ℝ → ℝ) (T : PhysOp 4) : Prop :=
  RetainedWeylRealization e L j χ retainedCut (retainedIntermediate l n) retainedShell
    retainedShell E R l (2*unequalQ n) s t w T

theorem retained_subset_sub {e L R l : ℝ} {j n : ℕ}
    {s t : Finset ℕ} {w : ℕ → Finset ℕ}
    (he : 0 < e) (hR : 0 < R) (hl : 0 < l) {χ : ℝ → ℝ}
    (hχ : Continuous χ) (hχs : HasCompactSupport χ)
    {E D : ℝ × ℝ → ℝ} (hE : Continuous E) (hD : Continuous D) {B C : ℝ}
    (hB : ∀ p, |E p| ≤ B) (hC : ∀ p, |D p| ≤ C) {S T : PhysOp 4}
    (hS : RetainedSubsetRealization e L R l j χ n s t w E S)
    (hT : RetainedSubsetRealization e L R l j χ n s t w D T) :
    RetainedSubsetRealization e L R l j χ n s t w (E-D) (S-T) := by
  intro ℓ h g v f hv hf hvp hfp
  rw [sub_apply,inner_sub_right,hS ℓ h g v f hv hf hvp hfp,hT ℓ h g v f hv hf hvp hfp]
  unfold retainedWeylSum
  rw [add_sub_add_comm,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro k _
    exact (retained_joint_sub (L:=L) (u:=2*unequalQ n) (η:=unequalEta k) he hR
      one_pos hl j ℓ hχ (retained_intermediate_smooth l n).continuous hχs hE hD hB hC h g v f hv hf).symm
  · apply Finset.sum_congr rfl
    intro m _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    exact (retained_joint_sub (L:=L) (u:=2) (η:=unequalEta k) he hR
      (zero_lt_one.trans_le (unequalQ_one_le m)) (by norm_num : (0:ℝ)<1/2)
      j ℓ hχ retained_shell_smooth.continuous hχs hE hD hB hC h g v f hv hf).symm

theorem retained_subset_residual {e L R l E₀ E₁ C₁ C₀ ρ ε : ℝ} {j n : ℕ}
    {s t : Finset ℕ} {w : ℕ → Finset ℕ}
    (he : 0 < e) (hR : 1 ≤ R) (hl : 0 < l)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχs : HasCompactSupport χ)
    {A S T : PhysOp 4}
    (h₀ : RetainedSubsetRealization e L R l j χ n s t w (fun _ => 1) A)
    (hS : RetainedSubsetRealization e L R l j χ n s t w
      (retainedRatioPanel E₀ ρ true ε E₁ C₁ C₀) S)
    (hT : RetainedSubsetRealization e L R l j χ n s t w
      (retainedRatioPanel E₀ ρ false ε E₁ C₁ C₀) T) :
    RetainedSubsetRealization e L R l j χ n s t w (retainedEnergyResidual E₀ E₁ C₁ C₀ ρ ε)
      (A - S - T) := by
  have hR0 := zero_lt_one.trans_le hR
  have h₁ := retained_subset_sub he hR0 hl hχ hχs continuous_const
    (retainedRatioPanel_continuous _ _ _ _ _ _ _) (B:=1) (fun _ => by simp)
    (retained_ratio_abs _ _ _ _ _ _ _) h₀ hS
  rw [retained_energy_residual_eq]
  refine retained_subset_sub he hR0 hl hχ hχs
    (continuous_const.sub (retainedRatioPanel_continuous _ _ _ _ _ _ _))
    (retainedRatioPanel_continuous _ _ _ _ _ _ _) (B:=1+1) ?_
    (retained_ratio_abs _ _ _ _ _ _ _) h₁ hT
  intro p
  exact (abs_sub _ _).trans (add_le_add (by simp) (retained_ratio_abs _ _ _ _ _ _ _ p))

#print axioms retained_subset_sub
#print axioms retained_subset_residual
end Wigner.Opposing.Tube
