module
public import WalkBessel
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-!
# Extending a Parseval equality from a dense family
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's setup.tex 13-18 at 51e85f4e, using Account 5's Wigner conventions.
-/
noncomputable section
namespace Wigner.Walk
open Filter Topology

/-- The nonnegative Parseval defect obeys the parallelogram law. -/
theorem dense_parseval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι α : Type*} [DecidableEq ι] {c : ℝ} (hc : 0 < c) (v : ι → H)
    (hv : ∀ i j, inner ℂ (v i) (v j) = if i = j then (c : ℂ) else 0)
    (u : α → H) (hu : DenseRange u)
    (he : ∀ y, (∑' i, ‖inner ℂ (u y) (v i)‖ ^ 2) = c * ‖u y‖ ^ 2)
    (x : H) : HasSum (fun i => ‖inner ℂ x (v i)‖ ^ 2) (c * ‖x‖ ^ 2) := by
  let F := fun z : H => fun i => ‖inner ℂ z (v i)‖ ^ 2
  have hs (z : H) : Summable (F z) :=
    summable_of_sum_le (fun _ => sq_nonneg _) (scaled_bessel hc v hv z)
  let D := fun z : H => c * ‖z‖ ^ 2 - ∑' i, F z i
  have hd (z : H) : 0 ≤ D z :=
    sub_nonneg.mpr ((hs z).tsum_le_of_sum_le (scaled_bessel hc v hv z))
  have hp (z w : H) : D (z+w) + D (z-w) = 2 * D z + 2 * D w := by
    have h : (∑' i, F (z+w) i) + (∑' i, F (z-w) i) =
        2 * (∑' i, F z i) + 2 * (∑' i, F w i) := by
      rw [← (hs _).tsum_add (hs _), ← tsum_mul_left, ← tsum_mul_left,
        ← ((hs z).mul_left 2).tsum_add ((hs w).mul_left 2)]
      apply tsum_congr
      intro i
      simp only [F, inner_add_left, inner_sub_left]
      rw [parallelogram_law_with_norm ℂ, mul_add]
    unfold D
    linear_combination c * (parallelogram_law_with_norm ℂ z w) - h
  have hle : D x ≤ 0 := by
    have hall (z : H) : D x ≤ 2 * c * ‖x - z‖ ^ 2 ∨ z ∉ Set.range u := by
      by_cases h : z ∈ Set.range u
      · obtain ⟨y,rfl⟩ := h
        have hz : D (u y) = 0 := sub_eq_zero.mpr (he y).symm
        have ht := hp (x-u y) (u y)
        rw [sub_add_cancel, hz] at ht
        have hb : D (x-u y) ≤ c * ‖x-u y‖ ^ 2 :=
          sub_le_self _ (tsum_nonneg fun i => sq_nonneg _)
        left
        linarith [hd (x-u y-u y)]
      exact Or.inr h
    have hx : D x ≤ 2 * c * ‖x - x‖ ^ 2 := by
      refine (isClosed_le continuous_const
        (show Continuous (fun z : H => 2 * c * ‖x-z‖ ^ 2) by fun_prop)).closure_subset_iff.mpr
          (fun z hz => (hall z).resolve_right (not_not.mpr hz)) (hu x)
    simpa using hx
  exact (sub_eq_zero.mp (le_antisymm hle (hd x))) ▸ (hs x).hasSum

#print axioms dense_parseval
end Wigner.Walk
