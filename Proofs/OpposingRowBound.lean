module
public import OpposingRowSplit

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingTemporal.Stationary.Low
open Flandrin.OpposingGlobal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open ContinuousLinearMap
open scoped InnerProductSpace Topology SchwartzMap

/-- Sum one fixed radial row using a bound on its middle-energy
sum and the exterior bound on each active cell. -/
theorem radial_one_row {e R q l : ℝ} (he : 0 < e) (hR : 1 ≤ R)
    (hq : 0 < q) (hl : 0 < l) {L u : ℝ} {j ℓ : ℕ}
    {χ χz : ℝ → ℝ} (hχ : Continuous χ) (hz : Continuous χz) (hχs : HasCompactSupport χ)
    {E₀ E₁ C₁ C₀ ρ ε : ℝ} {v f : 𝓢(ℝ,ℂ)} (hv : HasCompactSupport (v:ℝ → ℂ))
    (hf : HasCompactSupport (f:ℝ → ℂ)) {s : Finset ℕ} (hs : ∀ k ∈ s, (2:ℝ)^k ≤ R)
    {A B : ℝ} (hB : 0 ≤ B) :
    let F := fun E k => radialBand e L R q (unequalEta k) l u j ℓ χ χz E v f
    ‖∑ k ∈ s, F (retainedEnergyMiddle E₀ E₁ C₁ C₀ ρ ε) k‖ ≤ A →
    (∀ k ∈ s, ‖F (energyExterior E₀ E₁ C₁ C₀) k‖ ≤ B / (R*q)) →
    ‖∑ k ∈ s, F (retainedEnergyResidual E₀ E₁ C₁ C₀ ρ ε) k‖ ≤ A + B/q := by
  intro F hm hx
  have hR₀ := zero_lt_one.trans_le hR
  let X := energyExterior E₀ E₁ C₁ C₀
  let Y := retainedEnergyMiddle E₀ E₁ C₁ C₀ ρ ε
  have heq (k : ℕ) : F (retainedEnergyResidual E₀ E₁ C₁ C₀ ρ ε) k = F X k + F Y k :=
    radial_energy_split he hR₀ hq hl L _ u j ℓ hχ hz hχs E₀ E₁ C₁ C₀ ρ ε v f hv hf
  simp_rw [heq]
  rw [Finset.sum_add_distrib,add_comm A]
  refine (norm_add_le _ _).trans (add_le_add ?_ hm)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hx).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (residual_count hR s hs) (by positivity : 0 ≤ B/(R*q))).trans_eq
    (by field_simp)

theorem radial_half_power_sum (t : Finset ℕ) :
    (∑ m ∈ t, (Real.sqrt (unequalQ m))⁻¹) ≤ (1-(Real.sqrt 2)⁻¹)⁻¹ := by
  have hs : 1 < Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg (2:ℝ)]
  have hh : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs
  have hp : 0 ≤ (Real.sqrt 2)⁻¹ := by positivity
  have hsqrt (m : ℕ) : Real.sqrt (unequalQ m) = (Real.sqrt 2)^m := by
    rw [← Real.sqrt_sq (show 0 ≤ (Real.sqrt 2)^m by positivity),pow_right_comm,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rfl
  simp only [hsqrt,← inv_pow]
  exact ((summable_geometric_of_lt_one hp hh).sum_le_tsum t (fun _ _ => by positivity)).trans_eq
    (tsum_geometric_of_lt_one hp hh)

#print axioms radial_one_row
#print axioms radial_half_power_sum
end Wigner.Opposing.Tube
