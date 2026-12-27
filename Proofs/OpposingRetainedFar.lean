module
public import OpposingRetainedFullBand

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingGlobal Flandrin.OpposingShell
open scoped InnerProductSpace SchwartzMap

def RetainedSelectionRealization (e L R l : ℝ) (j : ℕ) (χ : ℝ → ℝ) (n N K : ℕ)
    (E : ℝ × ℝ → ℝ) (T : PhysOp 4) : Prop :=
  RetainedWeylRealization e L j χ retainedCut (retainedIntermediate l n) retainedShell
    retainedShell E R l (2*unequalQ n) (Finset.range K) (Finset.Ioc n N) (fun _ => Finset.range K) T

/-- The full spatial multiplier on the retained intermediate and high
bands is the literal masked physical integral. -/
theorem retained_far_realization {e L R l : ℝ} {j : ℕ} {χ : ℝ → ℝ}
    {hR : 1 ≤ R} {n N K : ℕ} (hl : 0 < l) (hl' : l ≤ 1/2)
    (hs : RetainedScales n R N K) (hi : Integrable (retainedAction e R hR j χ) volume) :
    RetainedSelectionRealization e L R l j χ n N K (fun _ => 1)
      (retainedIntegral (retainedAction e R hR j χ) (retainedFar e L R l N K)) := by
  intro ℓ h g v f _ _ _ _
  rw [retained_far_integral hi hl hl' hs.lower]
  simp only [add_apply,op_sum_apply,inner_add_right,inner_sum,retainedWeylSum]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro k _
    refine retained_full_band k (mul_pos one_pos hl)
      (retained_band_integrable k hi (retained_intermediate_smooth l n).continuous
        (retained_intermediate_range hl hl' n)) ?_ h _ v f
    intro τ hτ
    rw [div_one,one_mul,one_mul]
    exact retained_intermediate_support hl hl' n hτ
  · apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro k _
    have hq := zero_lt_one.trans_le (unequalQ_one_le m)
    refine retained_full_band k (mul_pos hq (by norm_num : (0:ℝ)<1/2))
      (retained_band_integrable k hi retained_shell_smooth.continuous retained_shell_range)
      ?_ h _ v f
    intro τ hτ hn
    have H := retained_shell_support _ hn
    rw [abs_of_pos (div_pos hτ hq),le_div_iff₀ hq,div_le_iff₀ hq] at H
    rw [mul_comm,mul_comm (unequalQ m) 2]
    exact H

#print axioms retained_far_realization
end Wigner.Opposing.Tube
