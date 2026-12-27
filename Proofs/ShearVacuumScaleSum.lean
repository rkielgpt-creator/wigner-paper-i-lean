module
public import ShearVacuumCancel
@[expose] public section
/-! An elementary telescoping bound for every finite mask of scales. -/
noncomputable section
namespace Wigner.SupplementPV
open Finset MeasureTheory

def primitive (s : ℝ) := 6 * |s| / (1 + |s|)

theorem primitive_window (s : ℝ) : 0 ≤ primitive s ∧ primitive s ≤ 6 := by
  unfold primitive
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem scaleMajor_step (s : ℝ) :
    scaleMajor s ≤ primitive s - primitive (s/2) := by
  have he : primitive s - primitive (s/2) = 6 * |s| / ((1+|s|)*(2+|s|)) := by
    unfold primitive
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    field_simp
    ring
  rw [he,le_div_iff₀ (by positivity)]
  unfold scaleMajor
  by_cases hs : |s| ≤ 1
  · have h₁ : (1+|s|)*(2+|s|) ≤ 6 := by nlinarith [abs_nonneg s]
    exact (mul_le_mul (min_le_left _ _) h₁ (by positivity) (by positivity)).trans_eq (mul_comm _ _)
  · have h₁ : (1+|s|)*(2+|s|) ≤ 6 * |s|^2 := by nlinarith
    have hh : (|s|^2)⁻¹ * (6 * |s|^2) = 6 := by
      have hp : 0 < |s| := by linarith
      field_simp
    exact (mul_le_mul (min_le_right _ _) h₁ (by positivity) (by positivity)).trans
      (hh.le.trans (by linarith))

theorem scaleMajor_sum (s : Finset ℕ) (μ r : ℝ) :
    (∑ j ∈ s, scaleMajor (μ * scale r j)) ≤ 6 := by
  let f (j : ℕ) := primitive (μ * scale r j)
  have hs : s ⊆ range (s.sup id + 1) := fun j hj =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hj))
  refine (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => by unfold scaleMajor; positivity)).trans ?_
  have hd (j : ℕ) : μ * scale r (j+1) = μ * scale r j / 2 := by
    rw [scale,scale,pow_succ]; ring
  apply le_trans (b:=∑ j ∈ range (s.sup id + 1), (f j - f (j+1)))
  · apply sum_le_sum
    intro j _
    unfold f
    rw [hd]
    exact scaleMajor_step _
  rw [sum_range_sub']
  exact (sub_le_self _ (primitive_window _).1).trans (primitive_window _).2

theorem cancelling_scale_sum {ψ : ℕ → ℝ → ℂ} {P : ℝ} (hP : 0 ≤ P)
    (s : Finset ℕ) (h : ∀ j ∈ s, CancellingBump (ψ j) P) (μ r : ℝ) :
    (∑ j ∈ s, ‖bumpIntegral (ψ j) (μ * scale r j)‖) ≤ 48 * P := by
  apply le_trans (sum_le_sum (fun j hj => (h j hj).estimate (μ * scale r j)))
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (scaleMajor_sum s μ r) (by positivity : 0 ≤ 8*P)).trans_eq
    (by ring)

#print axioms scaleMajor_sum
#print axioms cancelling_scale_sum
end Wigner.SupplementPV
