module
public import OpposingLowActualReduction

@[expose] public section

/-! Exact finite dyadic partition of the physical time window. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Wigner.Opposing.Tube Flandrin.OpposingGlobal
open Flandrin.OpposingShell Flandrin.InverseCutoff
open scoped ContDiff
variable {M τ₀ : ℝ} {l u : ℤ}

def actualGrid (l u : ℤ) : Finset ℤ :=
  (Finset.range (u+1-l).toNat).image (fun k : ℕ => l+(k:ℤ)+1)

theorem actualGrid_sum (l u : ℤ) (τ : ℝ) :
    ∑ i ∈ actualGrid l u, actualZ (τ/dyadic i) =
      actualBump (τ/dyadic (l+((u+1-l).toNat:ℤ))) - actualBump (τ/dyadic l) := by
  have hinj : InjOn (fun k : ℕ => l+(k:ℤ)+1) (↑(Finset.range (u+1-l).toNat) : Set ℕ) :=
    fun _ _ _ _ h => by simpa using h
  rw [actualGrid,Finset.sum_image hinj]
  let F (k : ℕ) := actualBump (τ/dyadic (l+(k:ℤ)))
  have he (k : ℕ) : actualZ (τ/dyadic (l+(k:ℤ)+1)) = F (k+1) - F k := by
    have hd : dyadic (l+(k:ℤ)+1) = dyadic (l+(k:ℤ))*2 := by
      rw [dyadic,dyadic,zpow_add₀ (by norm_num),zpow_one]
    simp only [F,actualZ,Nat.cast_add,Nat.cast_one,← add_assoc,hd]
    have hp := dyadic_pos (l+(k:ℤ))
    rw [show 2*(τ/(dyadic (l+(k:ℤ))*2)) = τ/dyadic (l+(k:ℤ)) by field_simp]
  simp_rw [he]
  rw [Finset.sum_range_sub F]
  simp [F]

theorem actualGrid_bounds (hl : M⁻¹ < dyadic (l+1)) (hu : dyadic u ≤ τ₀)
    {i : ℤ} (hi : i ∈ actualGrid l u) (hM : 0 < M) :
    1 ≤ M*dyadic i ∧ dyadic i ≤ 2*τ₀ := by
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
  have hk' := Finset.mem_range.mp hk
  have hd : dyadic (u+1) = 2*dyadic u := by
    rw [dyadic,dyadic,zpow_add₀ (by norm_num),zpow_one,mul_comm]
  constructor
  · rw [mul_comm,← div_le_iff₀ hM,one_div]
    exact hl.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
  · exact (show dyadic (l+(k:ℤ)+1) ≤ dyadic (u+1) from
      zpow_le_zpow_right₀ (by norm_num) (by omega)).trans
      (hd.trans_le (mul_le_mul_of_nonneg_left hu (by norm_num)))

theorem actualGrid_covered (hu : τ₀ < dyadic (u+1)) (l : ℤ) {τ : ℝ}
    (ht : 0 < τ) (hτ : τ ≤ τ₀) :
    ∑ i ∈ actualGrid l u, actualZ (τ/dyadic i) = 1 - actualBump (τ/dyadic l) := by
  have hd := dyadic_pos (l+((u+1-l).toNat:ℤ))
  rw [actualGrid_sum,actualBump_plateau.one]
  rw [abs_of_pos (div_pos ht hd),div_le_one hd]
  exact (hτ.trans hu.le).trans (zpow_le_zpow_right₀ (by norm_num) (by omega))

end Flandrin.OpposingTemporal.Stationary.Low
