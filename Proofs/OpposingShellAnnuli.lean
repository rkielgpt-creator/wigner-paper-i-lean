module
public import OpposingShellResolution
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

noncomputable section
namespace Flandrin.OpposingShell
open Real Finset
open scoped ComplexConjugate InnerProductSpace
variable {ι κ τ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory ContinuousLinearMap
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable {R k M : ℝ} {w : ℕ}

def radius (M : ℝ) (i : ℤ) := √(M*dyadic i)

theorem radius_pos (hM : 0 < M) (i : ℤ) : 0 < radius M i :=
  Real.sqrt_pos.mpr (mul_pos hM (dyadic_pos i))

theorem radius_sq (hM : 0 < M) (i : ℤ) : radius M i^2 = M*dyadic i :=
  Real.sq_sqrt (mul_pos hM (dyadic_pos i)).le

theorem radius_ratio (hM : 0 < M) (i q : ℤ) :
    radius M i^2 = radius M q^2 * dyadic (i-q) := by
  rw [radius_sq hM,radius_sq hM,dyadic,dyadic,dyadic, mul_assoc,
    ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),show q+(i-q) = i by omega]

def annulus (M : ℝ) (i : ℤ) : Set X :=
  {x | ‖x‖^2/M ∈ Set.Ico (dyadic i) (dyadic (i+1))}

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem annulus_disjoint {i j : ℤ} (h : i < j) :
    Disjoint (annulus (X:=X) M i) (annulus M j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have he : dyadic (i+1) ≤ dyadic j :=
    zpow_le_zpow_right₀ (by norm_num) (show i+1 ≤ j by omega)
  exact (hx.2.trans_le (he.trans hy.1)).false

theorem annulus_partition [Nontrivial X] (hM : 0 < M) :
    Partition (volume : Measure X) (annulus M) := by
  refine ⟨fun i => measurableSet_Ico.preimage
    (show Measurable (fun x : X => ‖x‖^2/M) by fun_prop),?_,?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact annulus_disjoint h
    · exact (annulus_disjoint h).symm
  · filter_upwards [Measure.ae_ne (volume : Measure X) 0] with x hx
    have hp : 0 < ‖x‖^2/M := div_pos (pow_pos (norm_pos_iff.mpr hx) 2) hM
    obtain ⟨i,hi⟩ := exists_mem_Ico_zpow hp (by norm_num : (1:ℝ) < 2)
    exact Set.mem_iUnion.mpr ⟨i,hi⟩

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem annulus_bounds (hM : 0 < M) {i : ℤ} {x : X} (hx : x ∈ annulus M i) :
    radius M i ≤ ‖x‖ ∧ ‖x‖ ≤ 2*radius M i := by
  have h₁ := (le_div_iff₀ hM).mp hx.1
  have h₂ := (div_lt_iff₀ hM).mp hx.2
  have he : dyadic (i+1) = dyadic i*2 := by unfold dyadic; rw [zpow_add₀ (by norm_num),zpow_one]
  rw [he] at h₂
  have hr := radius_pos hM i
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [radius_sq hM,mul_comm]
    exact h₁
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,radius_sq hM]
    nlinarith [mul_pos hM (dyadic_pos i)]

end Flandrin.OpposingShell
