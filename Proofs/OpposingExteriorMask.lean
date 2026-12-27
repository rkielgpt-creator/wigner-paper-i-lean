module
public import OpposingExteriorCells
public import OpposingLowUniformPlateauDot

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Exterior
open MeasureTheory Set Filter
open scoped ComplexConjugate SchwartzMap ContDiff

open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)

/-- A positive-side restriction of the shell. Only the values at
positive normalized times are used in the retained energy kernel. -/
def positive (l : ℝ) (χ : ℝ → ℝ) (z : ℝ) : ℝ :=
  Real.smoothTransition (z/l)*χ z

theorem positive_chart {l u : ℝ} (hl : 0 < l) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hs : ∀ z, 0 < z → χ z ≠ 0 → z ∈ Icc l u) :
    ContDiff ℝ ∞ (positive l χ) ∧ tsupport (positive l χ) ⊆ Icc l u := by
  refine ⟨(Real.smoothTransition.contDiff.comp
    (show ContDiff ℝ ∞ (fun z : ℝ => z/l) by fun_prop)).mul hχ,closure_minimal ?_ isClosed_Icc⟩
  intro z hz
  have hn : Real.smoothTransition (z/l)*χ z ≠ 0 := hz
  have hz₀ : 0 < z := by
    by_contra! hh
    exact (left_ne_zero_of_mul hn)
      (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hh hl.le))
  exact hs z hz₀ (right_ne_zero_of_mul hn)

theorem kernel_positive {l : ℝ} (hl : 0 < l) (e L R q η u : ℝ) (j k : ℕ)
    (χ χz : ℝ → ℝ) (E : ℝ × ℝ → ℝ) (g U V : ℝ) :
    kernel e L R q η l u j k χ (positive l χz) E g U V =
      kernel e L R q η l u j k χ χz E g U V := by
  unfold kernel
  apply setIntegral_congr_fun measurableSet_Icc
  intro z hz
  have hs : positive l χz z = χz z := by
    rw [positive,Real.smoothTransition.one_of_one_le ((one_le_div hl).mpr hz.1),one_mul]
  simp only [retainedBandValue,separatedOriginalPhysicalIntegrandDot,
    separatedOriginalPhysicalCutoffDot,hs]

theorem plateau : LowPlateauDot retainedCut := by
  refine ⟨retained_cut_smooth,retained_cut_one,fun x hx => retained_cut_zero x hx.le,?_⟩
  intro x
  unfold retainedCut
  exact Flandrin.OpposingGlobal.centeredBump_even (r:=2) (by norm_num) x

end Wigner.Opposing.Tube.Exterior
