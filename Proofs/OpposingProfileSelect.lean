module
public import OpposingProfileGrid

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff
open Real
open Flandrin.OpposingCutoff.Small (EnergyMask annularMask diskMask LowMask lowWeight)

variable {e M q U V s T : ℝ}

theorem profile_tiny_lower (hM : 0 < M) (hq : 0 < q) (hq' : q ≤ 1)
    (hV : tinyEnergy M q ≤ V) : 1/M^3 ≤ V/(M*q^2) := by
  calc
    _ ≤ 1/(M*q)^3 := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right hM.le hq') 3)
    _ = tinyEnergy M q/(M*q^2) := by unfold tinyEnergy; field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hV (by positivity)

theorem profile_select (hs : 0 < s) (hT : 0 < T) (hM : 0 < M)
    (hU : 0 < U) (hV : 0 < V) (i k n : ℤ) {x : ℝ × ℝ}
    (hz : x.1/dyadic i ∈ Icc (1/2:ℝ) 2) :
    selectedWeight e (fun _ => 1) (shellProfile s T) (dyadicParams M (i,k,n)) U V x =
      (((annularMask s T).fn (U/M) * actualZ (gamma (shearB e) x.1 x.2/dyadic k) *
        profileStep T ((V/(M*dyadic i^2))/dyadic n^2):ℝ):ℂ) := by
  have hq := dyadic_pos i
  have hr := dyadic_pos n
  simp only [selectedWeight,shellProfile,dyadicParams,inputScale,Complex.ofReal_one,mul_one,
    chartGuard_one hz,profile_output_eq hs T (show 0 ≤ U/M by positivity),
    profile_input_eq hT (show 0 ≤ V/(M*dyadic i^2*dyadic n^2) by positivity),
    div_div]

theorem profile_low_mask (hM : 0 < M) (q s T U V : ℝ) :
    lowEnergyMask M q s T (U,V) =
      (((annularMask s T).fn (U/M) * (diskMask T).fn (V/(M*q^2)):ℝ):ℂ) := by
  rw [lowEnergyMask,retainedEnergyMask,inv_pow,inv_pow,sq_sqrt hM.le,
    mul_pow,sq_sqrt hM.le,inv_mul_eq_div,inv_mul_eq_div,mul_comm (q^2),Complex.ofReal_mul]

#print axioms profile_tiny_lower
#print axioms profile_select
#print axioms profile_low_mask
end Flandrin.OpposingTemporal.Stationary.Low
