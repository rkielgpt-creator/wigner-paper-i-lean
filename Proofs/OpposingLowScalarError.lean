module
public import OpposingLowCartesianPair

@[expose] public section

/-! A uniform scalar energy error controls the Cartesian operator
error with exactly the same constant. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingShell Wigner.PaperOneTrapasso
open Flandrin.OpposingCutoff.Small (Four retainedBlock LowMask)
open scoped InnerProductSpace Topology Real

variable {e M q d K D : ℝ} {χ : ℝ → ℝ} {m : ℝ × ℝ → ℂ}
variable {A : ℕ → Operator ℝ} {H : Operator Four}

theorem radialCoeff_root (x : Data Four) (I : Finset HarmonicLabel) :
    √(∑ i ∈ I, ‖radialCoeff x i‖^2) ≤ ‖x‖ := by
  have h : ∑ i ∈ I, ‖radialCoeff x i‖^2 ≤ ‖x‖^2 :=
    (harmonicCopy_orthogonal.norm_sum (modeCoeff harmonicCopy x) I).symm.trans_le
      (pow_le_pow_left₀ (norm_nonneg _) (modeCoeff_bessel harmonicCopy_orthogonal x I) _)
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (norm_nonneg _))

theorem harmonic_pair_bound (v f : Data Four) {F : HarmonicLabel → ℂ} {z : ℂ}
    (hD : 0 ≤ D) (hz : HasSum F z)
    (h : ∀ i, ‖F i‖ ≤ D * (‖radialCoeff v i‖*‖radialCoeff f i‖)) :
    ‖z‖ ≤ D*(‖v‖*‖f‖) := by
  apply le_of_tendsto hz.norm
  apply Eventually.of_forall
  intro I
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans ?_)
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hD
  exact (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
    (mul_le_mul (radialCoeff_root v I) (radialCoeff_root f I)
      (Real.sqrt_nonneg _) (norm_nonneg _))

def ScalarError (e M q s T K : ℝ) (j : ℕ) (χ : ℝ → ℝ) (m : ℝ × ℝ → ℂ)
    (A : ℕ → Operator ℝ) (D : ℝ) :=
  0 ≤ D ∧ ∀ (ℓ : ℕ) (v f : positiveEnergy),
    ‖retainedLowPair e M q s T K j χ m ℓ (v:Data ℝ) (f:Data ℝ) -
      ⟪(v:Data ℝ),A (ℓ+1) (f:Data ℝ)⟫_ℂ‖ ≤ D * (‖v‖*‖f‖)

theorem ScalarError.opNorm {s T : ℝ} {j : ℕ}
    (h : ScalarError e M q s T K j χ m A D) (hH : CartesianBlock A H)
    (hm : LowMask (paperB e) q d m) (he : 0 < e) (hM : 0 < M)
    (hq : 0 < q) (hq' : q ≤ 1) (hd : d ≤ 1) (hK : 0 < K) (hχ : Continuous χ) :
    ‖physicalCoordinates (retainedBlock s T M q
      (block 4 e (one_div_pos.mpr hM) M j χ m)) - H‖ ≤ D := by
  let Y := physicalCoordinates (retainedBlock s T M q
    (block 4 e (one_div_pos.mpr hM) M j χ m))
  have hx (v f : Data Four) : ‖⟪v,(Y-H) f⟫_ℂ‖ ≤ D * (‖v‖ * ‖f‖) := by
    change ‖⟪v,Y f - H f⟫_ℂ‖ ≤ _
    rw [inner_sub_right]
    exact harmonic_pair_bound v f h.1
      ((physical_low_pair hm he hM hq hq' hd hK hχ s T j v f).sub (hH.pair v f))
      (fun i => h.2 i.1 (modeCoeff harmonicCopy v i) (modeCoeff harmonicCopy f i))
  apply ContinuousLinearMap.opNorm_le_bound _ h.1
  intro x
  let y := (Y-H) x
  have hy : ‖y‖^2 ≤ ‖y‖ * (D*‖x‖) := by
    calc
      _ = ‖⟪y,y⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K,norm_pow]; simp
      _ ≤ D * (‖y‖ * ‖x‖) := hx y x
      _ = _ := by ring
  change ‖y‖ ≤ _
  rcases (norm_nonneg y).eq_or_lt with hz | hz
  · rw [← hz]
    exact mul_nonneg h.1 (norm_nonneg _)
  · rw [sq] at hy
    exact le_of_mul_le_mul_left hy hz

end Flandrin.OpposingTemporal.Stationary.Low
