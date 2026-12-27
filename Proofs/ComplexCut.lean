module
public import Cut
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
namespace Flandrin
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
theorem complexCut_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (Q R : α → ℝ) (f : α → ℂ) (hq : Measurable Q) (hr : Measurable R) (hR : ∀ x, 0 ≤ R x)
    (hf : Integrable f μ) :
    Tendsto (fun n => ∫ x in regularCut Q R n, f x ∂μ) atTop
      (𝓝 (∫ x in {z | Q z ≤ 0}, f x ∂μ)) := by
  have hS := measurable_regularCut Q R hq hr
  have hZ : MeasurableSet {z | Q z ≤ 0} := measurableSet_le hq measurable_const
  simp_rw [← integral_indicator (hS _), ← integral_indicator hZ]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
  · exact fun n => hf.aestronglyMeasurable.indicator (hS n)
  · exact hf.norm
  · intro n
    filter_upwards with x
    by_cases hx : x ∈ regularCut Q R n <;> simp [hx]
  · filter_upwards with x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [regularCut_eventually Q R hR x] with n hn
    by_cases h : Q x ≤ 0 <;> simp [Set.indicator,hn,h]

theorem complexCut_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (Q R : α → ℝ) (f:α→ℂ) (hq : Measurable Q) (hr : Measurable R) (hR : ∀ x, 0 ≤ R x)
    (hf : Integrable f μ) (B:ℝ) (hn : ∀n, ‖∫x in regularCut Q R n,f x ∂μ‖≤B) :
    ‖∫x in {z|Q z≤0},f x ∂μ‖≤B :=
  le_of_tendsto ((complexCut_integral Q R f hq hr hR hf).norm) (Eventually.of_forall hn)
#print axioms complexCut_bound
end
end Flandrin
