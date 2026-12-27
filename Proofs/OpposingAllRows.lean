module
public import OpposingRowBound

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingTemporal.Stationary.Low
open Flandrin.OpposingGlobal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open ContinuousLinearMap
open scoped InnerProductSpace Topology SchwartzMap


def RowEstimates (e L R q l u : ℝ) (j ℓ : ℕ) (χ χz : ℝ → ℝ)
    (E₀ E₁ C₁ C₀ ρ ε : ℝ) (v f : ℝ → ℂ) (s : Finset ℕ) (A B : ℝ) : Prop :=
  let F := fun E k => radialBand e L R q (unequalEta k) l u j ℓ χ χz E v f
  ‖∑ k ∈ s, F (retainedEnergyMiddle E₀ E₁ C₁ C₀ ρ ε) k‖ ≤ A / Real.sqrt q ∧
    ∀ k ∈ s, ‖F (energyExterior E₀ E₁ C₁ C₀) k‖ ≤ B / (R*q)

def radialConstant (A B : ℝ) := (1+(1-(Real.sqrt 2)⁻¹)⁻¹)*A+3*B

theorem radial_sum_of_estimates {e R l L E₀ E₁ C₁ C₀ ρ ε A B : ℝ} {j ℓ n : ℕ}
    {s t : Finset ℕ} {w : ℕ → Finset ℕ} {χ : ℝ → ℝ}
    (he : 0 < e) (hR : 1 ≤ R) (hl : 0 < l) (hχ : Continuous χ) (hχs : HasCompactSupport χ)
    {v f : 𝓢(ℝ,ℂ)} (hv : HasCompactSupport (v:ℝ → ℂ)) (hf : HasCompactSupport (f:ℝ → ℂ))
    (hs : ∀ k ∈ s, (2:ℝ)^k ≤ R) (hw : ∀ m ∈ t, ∀ k ∈ w m, (2:ℝ)^k ≤ R)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hI : RowEstimates e L R 1 l (2*unequalQ n) j ℓ χ (retainedIntermediate l n)
      E₀ E₁ C₁ C₀ ρ ε v f s A B)
    (hH : ∀ m ∈ t, RowEstimates e L R (unequalQ m) (1/2) 2 j ℓ χ retainedShell
      E₀ E₁ C₁ C₀ ρ ε v f (w m) A B) :
    ‖radialSum e L R l j ℓ χ n s t w (retainedEnergyResidual E₀ E₁ C₁ C₀ ρ ε) v f‖ ≤
      radialConstant A B := by
  let E := retainedEnergyResidual E₀ E₁ C₁ C₀ ρ ε
  let H (m k : ℕ) := radialBand e L R (unequalQ m) (unequalEta k) (1/2) 2 j ℓ χ
    retainedShell E v f
  have hi := radial_one_row he hR one_pos hl hχ (retained_intermediate_smooth l n).continuous
    hχs hv hf hs hB hI.1 hI.2
  rw [Real.sqrt_one,div_one,div_one] at hi
  have hh (m : ℕ) (hm : m ∈ t) : ‖∑ k ∈ w m, H m k‖ ≤
      A / Real.sqrt (unequalQ m) + B / unequalQ m :=
    radial_one_row he hR (zero_lt_one.trans_le (unequalQ_one_le m)) (by norm_num : (0:ℝ)<1/2)
      hχ retained_shell_smooth.continuous hχs hv hf (hw m hm) hB (hH m hm).1 (hH m hm).2
  have hu : (∑ m ∈ t, (unequalQ m)⁻¹) ≤ 2 := by
    have h := (summable_geometric_two.sum_le_tsum t (fun _ _ => by positivity)).trans_eq tsum_geometric_two
    simpa only [unequalQ,one_div,inv_pow] using h
  rw [radialSum]
  refine (norm_add_le _ _).trans ((add_le_add hi
    ((norm_sum_le _ _).trans (Finset.sum_le_sum hh))).trans ?_)
  rw [Finset.sum_add_distrib]
  simp_rw [div_eq_mul_inv,← Finset.mul_sum]
  exact (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left (radial_half_power_sum t) hA)
    (mul_le_mul_of_nonneg_left hu hB))).trans_eq (by unfold radialConstant; ring)

#print axioms radial_sum_of_estimates
end Wigner.Opposing.Tube
