module
public import OpposingCompFourier

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace


def wholeSet (i : ℤ) := {ξ : ℝ | 1 ≤ |ξ| * dyadic i ∧ |ξ| * dyadic i < 2}
def nearSet (a b : ℝ) (i : ℤ) := {ξ : ℝ | |ξ| * dyadic i ∈ Icc a b}

def wholeBand (i : ℤ) : Symbol ℝ where
  value := (wholeSet i).indicator (fun _ => (1:ℂ))
  measurable := measurable_const.indicator
    (show MeasurableSet (wholeSet i) from (measurableSet_Ico.preimage (by fun_prop : Measurable
      (fun ξ : ℝ => |ξ| * dyadic i))))
  bound ξ := by by_cases h : ξ ∈ wholeSet i <;> simp [h]

def nearBand (a b : ℝ) (i : ℤ) : Symbol ℝ where
  value := (nearSet a b i).indicator (fun _ => (1:ℂ))
  measurable := measurable_const.indicator
    (measurableSet_Icc.preimage (by fun_prop : Measurable (fun ξ : ℝ => |ξ| * dyadic i)))
  bound ξ := by by_cases h : ξ ∈ nearSet a b i <;> simp [h]

def offBand (a b : ℝ) (i k : ℤ) : Symbol ℝ where
  value := (wholeSet (i+k) \ nearSet a b i).indicator (fun _ => (1:ℂ))
  measurable := measurable_const.indicator ((measurableSet_Ico.preimage
    (by fun_prop : Measurable (fun ξ : ℝ => |ξ| * dyadic (i+k)))).diff
    (measurableSet_Icc.preimage (by fun_prop : Measurable (fun ξ : ℝ => |ξ| * dyadic i))))
  bound ξ := by by_cases h : ξ ∈ wholeSet (i+k) \ nearSet a b i <;> simp [h]

theorem offBand_mem {a b ξ : ℝ} {i k : ℤ} :
    (offBand a b i k).value ξ ≠ 0 ↔
      (1 ≤ |ξ| * dyadic (i+k) ∧ |ξ| * dyadic (i+k) < 2) ∧ |ξ| * dyadic i ∉ Icc a b := by
  simp [offBand,wholeSet,nearSet,Set.indicator,and_assoc]

end Flandrin.OpposingTemporal.Stationary.Low.Comparable

