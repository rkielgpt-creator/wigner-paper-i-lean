module
public import OpposingRelScalar
public import OpposingLowResidualSplit

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff

/-- The central deletion kills an entire dyadic shell until Mq is
large compared with L/c₀. This is exact, including the endpoints. -/
theorem actual_shell_active {e M q L l c₀ : ℝ} (hM : 0 < M) (hq : 0 < q) (hL : 0 < L)
    (hc : 0 < c₀) {p : ℝ × ℝ}
    (h : actualShell e M (1/2) l L c₀ (fun τ => retainedCut (τ/l)) q p ≠ 0) :
    L < 4*c₀*(M*q) := by
  unfold actualShell at h
  split at h
  next hp =>
    have hz : actualZ (p.1/q) ≠ 0 := by
      intro hn
      exact h (by rw [hn,mul_zero,Complex.ofReal_zero])
    have hτ := (div_le_iff₀ hq).mp (actualZ_support (div_pos hp.1 hq) hz).2
    have hn : 1 < |tubeCoordinate e p/(L*(1/M))| := by
      by_contra! ht
      apply h
      rw [actualFactors,actualBump_plateau.one _ ht,sub_self,zero_mul,zero_mul,
        mul_zero,zero_mul,Complex.ofReal_zero]
    have hu : |tubeCoordinate e p/(c₀*p.1)| ≤ 2 := by
      by_contra! ht
      apply h
      simp [actualFactors,actualBump_plateau.zero _ ht]
    rw [abs_div,abs_of_pos (by positivity : 0 < L*(1/M)),
      lt_div_iff₀ (by positivity),one_mul,← mul_div_assoc,mul_one] at hn
    rw [abs_div,abs_of_pos (mul_pos hc hp.1),div_le_iff₀ (mul_pos hc hp.1)] at hu
    have h' := hn.trans_le (hu.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hτ hc.le) (by norm_num)))
    exact ((div_lt_iff₀ hM).mp h').trans_eq (by ring)
  next => exact (h rfl).elim

theorem residual_inactive {e M s T L l c₀ : ℝ} {i : ℤ}
    (hM : 0 < M) (hL : 0 < L) (hc : 0 < c₀) (h : ¬ L < 4*c₀*(M*dyadic i))
    (j ℓ : ℕ) (χ ψE : ℝ → ℝ) (H : VAmplitude) (J : Finset Triple) (v f : Data ℝ) :
    let m := actualShell e M (1/2) l L c₀ (fun τ => retainedCut (τ/l)) (dyadic i)
    residualPair e M s T j χ m ℓ ψE H J i v f = 0 := by
  intro m
  have hz (p : ℝ × ℝ) : m p = 0 :=
    Classical.byContradiction (fun hn => h (actual_shell_active hM (dyadic_pos i) hL hc hn))
  simp [residualPair,lowDensity,Flandrin.OpposingCutoff.Small.lowWeight,hz]

#print axioms actual_shell_active
#print axioms residual_inactive
end Flandrin.OpposingTemporal.Stationary.Low
