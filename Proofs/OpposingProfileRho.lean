module
public import OpposingProfileMask

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff
open Real
open Flandrin.OpposingCutoff.Small (EnergyMask annularMask diskMask LowMask lowWeight)

def profileRadialGrid (n : ℕ) := (Finset.range n).image (fun k : ℕ => -(k:ℤ))

theorem profile_radial_grid_unit (n : ℕ) {i : ℤ} (hi : i ∈ profileRadialGrid n) :
    dyadic i ≤ 1 := by
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
  exact (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : -(k:ℤ) ≤ 0)).trans_eq
    (zpow_zero _)

theorem profile_radial_sum (T y : ℝ) (n : ℕ) :
    ∑ i ∈ profileRadialGrid n, profileStep T (y/(dyadic i)^2) =
      (diskMask T).fn y - (diskMask T).fn (4^n*y) := by
  let F (k : ℕ) := (diskMask T).fn (4^k*y)
  have hi : InjOn (fun k : ℕ => -(k:ℤ)) (↑(Finset.range n) : Set ℕ) :=
    fun _ _ _ _ h => by simpa using h
  have he (k : ℕ) :
      profileStep T (y/(dyadic (-(k:ℤ)))^2) = F k - F (k+1) := by
    have ht : y/(dyadic (-(k:ℤ)))^2 = 4^k*y := by
      rw [dyadic,zpow_neg,zpow_natCast,inv_pow,div_inv_eq_mul,← pow_mul,mul_comm k,pow_mul]
      norm_num
      ring
    rw [ht,profileStep]
    unfold F
    rw [pow_succ,show 4^k*4*y = (4:ℝ)*(4^k*y) by ring]
  rw [profileRadialGrid,Finset.sum_image hi]
  simp_rw [he]
  rw [Finset.sum_range_sub' F]
  simp [F]

theorem profile_radial_grid {M T : ℝ} (hM : 0 < M) (hT : 0 < T) :
    ∃ R : Finset ℤ, (∀ i ∈ R, dyadic i ≤ 1) ∧
      ∀ y : ℝ, 1/M^3 ≤ y →
        ∑ i ∈ R, profileStep T (y/(dyadic i)^2) = (diskMask T).fn y := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*T^2*M^3) (by norm_num : (1:ℝ) < 4)
  refine ⟨profileRadialGrid n,fun _ hi => profile_radial_grid_unit n hi,?_⟩
  intro y hy
  have h : 2*T^2 ≤ 4^n*y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hy (by positivity))
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    exact hn.le
  rw [profile_radial_sum,profile_disk_off hT _ h,sub_zero]

#print axioms profile_radial_grid_unit
#print axioms profile_radial_sum
#print axioms profile_radial_grid
end Flandrin.OpposingTemporal.Stationary.Low
