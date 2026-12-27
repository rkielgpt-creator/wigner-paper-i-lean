module
public import OpposingRowCellInput

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Real
open scoped InnerProductSpace Topology SchwartzMap ContDiff

theorem row_prefactor {q : ℝ} {j : ℕ} (hq : 1 ≤ q) (hj : j ≤ 2) :
    q^((j:ℝ)/2)/q^2 * Real.sqrt q ≤ (Real.sqrt q)⁻¹ := by
  have hq' := zero_lt_one.trans_le hq
  have hp : q^((j:ℝ)/2) ≤ q := by
    have hj' : (j:ℝ) ≤ 2 := by exact_mod_cast hj
    exact (Real.rpow_le_rpow_of_exponent_le hq (show (j:ℝ)/2 ≤ 1 by linarith)).trans_eq
      (Real.rpow_one q)
  rw [← one_div,le_div_iff₀ (by positivity),mul_assoc,← sq,Real.sq_sqrt hq'.le]
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp (sq_nonneg q)) hq'.le).trans_eq
    (by field_simp)

theorem row_cells_bound {e L R q l u E₀ E₁ C₁ C₀ ρ ε ν r J B A N T : ℝ} {j n : ℕ}
    {χ χz : ℝ → ℝ} {v f : ℝ → ℂ} {s : Finset ℕ} (hR : 1 ≤ R) (hq : 1 ≤ q) (hj : j ≤ 2)
    (hJ : 0 ≤ J) (hN : 0 ≤ N) (hT : 0 ≤ T) (hA : 3*Real.pi*J*T ≤ A) (hB : B ≤ A)
    (hs : (∑ k ∈ s, rowModeDecay ν r q (R*q^2*unequalEta k) (n+1)) ≤ T)
    (hm : ∀ k ∈ s, ‖radialBand e L R q (unequalEta k) l u j n χ χz
        (retainedEnergyMiddle E₀ E₁ C₁ C₀ ρ ε) v f‖ ≤
      (3*(Real.pi*(q^((j:ℝ)/2)/q^2)*
        (J*Real.sqrt q*rowModeDecay ν r q (R*q^2*unequalEta k) (n+1))))*N)
    (hx : ∀ k ∈ s, ‖radialBand e L R q (unequalEta k) l u j n χ χz
        (energyExterior E₀ E₁ C₁ C₀) v f‖ ≤ B/(R*q)*N) :
    RowEstimates e L R q l u j n χ χz E₀ E₁ C₁ C₀ ρ ε v f s (A*N) (A*N) := by
  have hq' := zero_lt_one.trans_le hq
  have hR' := zero_lt_one.trans_le hR
  constructor
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hm).trans ?_)
    rw [← Finset.sum_mul,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
    calc
      _ ≤ 3*(Real.pi*(q^((j:ℝ)/2)/q^2)*(J*Real.sqrt q*T))*N := by
        apply mul_le_mul_of_nonneg_right _ hN
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 3*Real.pi*J*T*(q^((j:ℝ)/2)/q^2*Real.sqrt q)*N := by ring
      _ ≤ A*(Real.sqrt q)⁻¹*N :=
        mul_le_mul_of_nonneg_right (mul_le_mul hA (row_prefactor hq hj) (by positivity)
          (le_trans (by positivity) hA)) hN
      _ = A*N/Real.sqrt q := by ring
  · intro k hk
    exact (hx k hk).trans ((mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hB (by positivity : 0 ≤ R*q)) hN).trans_eq (by ring))

#print axioms row_prefactor
#print axioms row_cells_bound
end Wigner.Opposing.Tube
