module
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
/-- The positive-definite regularization for Q an affine PSD quadratic and R the squared
Euclidean norm. The offset threshold is essential to eventual membership on Q=0. -/
def regularCut {α : Type*} (Q R : α → ℝ) (n : ℕ) : Set α :=
  {x | Q x + R x/((n:ℝ)+1)^2 ≤ 1/((n:ℝ)+1)}
theorem regularCut_eventually {α : Type*} (Q R : α → ℝ)
    (hR : ∀ x, 0 ≤ R x) (x : α) :
    ∀ᶠ n in atTop, (x ∈ regularCut Q R n ↔ Q x ≤ 0) := by
  by_cases hq : Q x ≤ 0
  · obtain ⟨N,hN⟩ := exists_nat_ge (R x)
    filter_upwards [eventually_ge_atTop N] with n hn
    refine iff_of_true ?_ hq
    change Q x + R x/((n:ℝ)+1)^2 ≤ 1/((n:ℝ)+1)
    have hNn : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have hh : R x ≤ (n:ℝ)+1 := by linarith
    have hr : 0 < (n:ℝ)+1 := by positivity
    have hd : R x/((n:ℝ)+1)^2 ≤ 1/((n:ℝ)+1) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hr) hr]
      nlinarith [mul_le_mul_of_nonneg_right hh hr.le]
    linarith
  · have ht : ∀ᶠ n : ℕ in atTop, 1/((n:ℝ)+1) < Q x :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually_lt_const (lt_of_not_ge hq)
    filter_upwards [ht] with n hn
    refine iff_of_false ?_ hq
    change ¬ Q x + R x/((n:ℝ)+1)^2 ≤ 1/((n:ℝ)+1)
    have h := div_nonneg (hR x) (sq_nonneg ((n:ℝ)+1))
    linarith

theorem measurable_regularCut {α : Type*} [MeasurableSpace α] (Q R : α → ℝ)
    (hq : Measurable Q) (hr : Measurable R) (n : ℕ) : MeasurableSet (regularCut Q R n) :=
  measurableSet_le (hq.add (hr.div_const _)) measurable_const

/-- Actual signed integral convergence for an arbitrary L¹ test without any zero-boundary
exception, monotonicity, or sign constraint on the test. Can be specialized to real
Schwartz Wigner tests once the corresponding physical Wigner map is available. -/
theorem regularCut_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (Q R f : α → ℝ) (hq : Measurable Q) (hr : Measurable R) (hR : ∀ x, 0 ≤ R x)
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

theorem regularCut_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (Q R f : α → ℝ) (hq : Measurable Q) (hr : Measurable R) (hR : ∀ x, 0 ≤ R x)
    (hf : Integrable f μ) (B : ℝ)
    (hn : ∀ n, |∫ x in regularCut Q R n, f x ∂μ| ≤ B) :
    |∫ x in {z | Q z ≤ 0}, f x ∂μ| ≤ B :=
  le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (regularCut_integral Q R f hq hr hR hf))
    (Eventually.of_forall hn)

#print axioms regularCut_integral
#print axioms regularCut_bound
end
end Flandrin
