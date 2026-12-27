module
public import OpposingLowScalarReduction
public import OpposingSmoothMask

@[expose] public section

/-! The actual low cutoffs on the positive quadrant. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Wigner.Opposing.Tube Flandrin.OpposingGlobal
open Flandrin.OpposingShell Flandrin.InverseCutoff
open scoped ContDiff

def actualBump : ℝ → ℝ := centeredBump 2 (by norm_num)

theorem actualBump_plateau : LowPlateauDot actualBump := by
  refine ⟨(centeredBump 2 (by norm_num)).contDiff,?_,?_,centeredBump_even _⟩
  · intro x hx
    exact centeredBump_one _ x (by simpa using hx)
  · intro x hx
    exact centeredBump_zero _ x hx.le

theorem actualBump_unit (x : ℝ) : actualBump x ∈ Icc (0:ℝ) 1 :=
  ⟨centeredBump_nonneg _ x,centeredBump_le_one _ x⟩

def actualZ (x : ℝ) := actualBump x - actualBump (2*x)

theorem actualZ_unit (x : ℝ) : actualZ x ∈ Icc (0:ℝ) 1 := by
  refine ⟨sub_nonneg.mpr ?_,(sub_le_self _ (actualBump_unit _).1).trans (actualBump_unit x).2⟩
  by_cases h : |x| ≤ 1
  · rw [actualBump_plateau.one x h]
    exact (actualBump_unit _).2
  rw [actualBump_plateau.zero _ (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)]
  exact (actualBump_unit x).1

theorem actualZ_support {x : ℝ} (hx : 0 < x) (h : actualZ x ≠ 0) : x ∈ Icc (1/2:ℝ) 2 := by
  constructor
  · by_contra! hu
    apply h
    rw [actualZ,actualBump_plateau.one _ (by rw [abs_of_pos hx]; linarith),
      actualBump_plateau.one _ (by rw [abs_of_pos (by positivity)]; linarith),sub_self]
  · by_contra! hu
    apply h
    rw [actualZ,actualBump_plateau.zero _ (by rw [abs_of_pos hx]; linarith),
      actualBump_plateau.zero _ (by rw [abs_of_pos (by positivity)]; linarith),sub_self]

theorem actual_detuning {b τ t c₀ : ℝ} (hb : 1 ≤ b) (ht : 0 < t) (hτ : 0 < τ)
    (hτ' : τ ≤ 1) (hc : 0 < c₀) (hc' : c₀ ≤ 1)
    (h : actualBump ((t-center b τ)/(c₀*τ)) ≠ 0) :
    |gamma b τ t| ≤ 3*c₀ := by
  have hb' := zero_lt_one.trans_le hb
  have hu : |(t-center b τ)/(c₀*τ)| ≤ 2 :=
    le_of_not_gt fun x => h (actualBump_plateau.zero _ x)
  rw [abs_div,abs_of_pos (mul_pos hc hτ)] at hu
  have hv := (div_le_iff₀ (mul_pos hc hτ)).mp hu
  obtain ⟨hl,hr⟩ := center_bounds hb hτ.le
  have hr' : center b τ ≤ 4*b := by nlinarith
  have hsum : |t+center b τ| ≤ 12*b := by
    rw [abs_of_pos (by linarith)]
    have := (abs_le.mp hv).2
    nlinarith [(mul_le_of_le_one_left hτ.le hc').trans hτ']
  have he : (t-center b τ)*(t+center b τ) = 8*b*τ*gamma b τ t := by
    nlinarith [gamma_identity (t:=t) hb'.ne' hτ.ne',center_sq (τ:=τ) hb'.le]
  have hw := mul_le_mul hv hsum (abs_nonneg _) (by positivity)
  rw [← abs_mul,he,abs_mul,abs_of_pos (by positivity : 0 < 8*b*τ)] at hw
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 8*b*τ)
  exact hw.trans_eq (by ring)

end Flandrin.OpposingTemporal.Stationary.Low
