module
public import OpposingGramOperators
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
Paper I supplement §6. The Schur constants for the majorants used at
the center of the caustic tube and for the leading temporal operator
after two integrations by parts. Only the Gram estimate is an input.
-/
noncomputable section
namespace Flandrin.OpposingGram
open MeasureTheory Real
open Flandrin.OpposingCutoff
open scoped ComplexConjugate InnerProductSpace

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  {F : ℝ → E} {H : ℝ → D}

omit [CompleteSpace E] in
theorem rows_of_decay (hF : MemLp F 2) {C κ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ)
    (h : ∀ x y, ‖⟪F x,F y⟫_ℂ‖ ≤ C / (1 + κ * |x-y|)^2) :
    rows F (C * (π/κ)) := by
  intro x
  let B (y : ℝ) := C * (1 + (κ * (x-y))^2)⁻¹
  have hB : Integrable B :=
    ((integrable_inv_one_add_mul_sq hκ.ne').comp_sub_left x).const_mul C
  have he : (∫ y, B y) = C * (π/κ) := by
    rw [show B = fun y => C * (1 + (κ * (x-y))^2)⁻¹ from rfl,integral_const_mul,
      integral_sub_left_eq_self (fun y => (1 + (κ*y)^2)⁻¹) volume x,
      integral_univ_inv_one_add_mul_sq, abs_of_pos hκ]
  have hb (y : ℝ) : ‖⟪F x,F y⟫_ℂ‖ ≤ B y := by
    refine (h x y).trans ?_
    unfold B
    rw [← div_eq_mul_inv]
    refine div_le_div_of_nonneg_left hC (by positivity) ?_
    rw [add_sq, mul_pow, mul_pow κ |x-y|,sq_abs]
    linarith only [mul_nonneg hκ.le (abs_nonneg (x-y))]
  have hi : Integrable (fun y => ‖⟪F x,F y⟫_ℂ‖) :=
    hB.mono' (hF.const_inner (𝕜:=ℂ) (F x)).aestronglyMeasurable.norm
      (ae_of_all _ fun y => by rw [norm_norm]; exact hb y)
  exact ⟨hi,(integral_mono hi hB hb).trans he.le⟩

theorem temporal_analysis (hF : MemLp F 2) {C L ρ p : ℝ}
    (hC : 0 ≤ C) (hL : 0 < L) (hρ : 0 < ρ) (hp : 0 < p)
    (h : ∀ x y, ‖⟪F x,F y⟫_ℂ‖ ≤ C * L * ρ^2 / (1 + L * ρ^2 * |x-y| / p)^2)
    (u : E) :
    ltwo (fun x => ⟪F x,u⟫_ℂ) ≤ √(C*π*p) * ‖u‖ := by
  have he : C*π*p = (C * L * ρ^2) * (π / (L * ρ^2 / p)) := by field_simp
  refine analysis hF ?_ (by positivity) u
  rw [he]
  apply rows_of_decay hF (by positivity) (by positivity)
  intro x y
  rw [div_mul_eq_mul_div]
  exact h x y

omit [CompleteSpace E] in
theorem center_analysis (hF : MemLp F 2) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (h : ∀ x y, ‖⟪F x,F y⟫_ℂ‖ ≤ C / (1 + |x-y| / r)^2) : rows F (C*π*r) := by
  rw [show C*π*r = C * (π / r⁻¹) by rw [div_inv_eq_mul,mul_assoc]]
  apply rows_of_decay hF hC (inv_pos.mpr hr)
  intro x y
  rw [inv_mul_eq_div]
  exact h x y

theorem center_rank_one (hF : MemLp F 2) (hH : MemLp H 2)
    {A B C r : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hr : 0 < r)
    (h₁ : ∀ x y, ‖⟪F x,F y⟫_ℂ‖ ≤ A / (1 + |x-y| / r)^2)
    (h₂ : ∀ x y, ‖⟪H x,H y⟫_ℂ‖ ≤ B / (1 + |x-y| / r)^2)
    {c : ℝ → ℂ} (hc : AEStronglyMeasurable c) (hb : ∀ x, ‖c x‖ ≤ C) (u : D) :
    ‖∫ x, (c x * ⟪H x,u⟫_ℂ) • F x‖ ≤ C * √(A*B) * π * r * ‖u‖ := by
  refine (rank_one hF (center_analysis hF hA hr h₁) (by positivity)
    hH (center_analysis hH hB hr h₂) (by positivity) hc hC hb u).trans ?_
  rw [show A*π*r*(B*π*r) = A*B*(π*r)^2 by ring,
    Real.sqrt_mul (mul_nonneg hA hB),Real.sqrt_sq (by positivity)]
  exact le_of_eq (by ring)

#print axioms rows_of_decay
#print axioms temporal_analysis
#print axioms center_rank_one
end Flandrin.OpposingGram
