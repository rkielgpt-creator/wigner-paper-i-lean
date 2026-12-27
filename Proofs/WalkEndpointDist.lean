module
public import PhysicalEndpoint
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

/-!
# Hausdorff convergence of the strip endpoint examples

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 161-164 at cfa6ea03, using Account 5's endpoint shapes
and uniform convergence of their analytic radius profiles.
-/

namespace Wigner.Walk
open Wigner.Strip.Endpoint Filter Topology Metric

/-- Contract a point of the larger disk into the smaller one along its ray. -/
private lemma contract_disk {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    {x : ℂ} (hx : ‖x‖ ≤ r + δ) : ∃ y : ℂ, ‖y‖ ≤ r ∧ dist x y ≤ δ := by
  have h : 0 < r + δ := add_pos hr hδ
  let a := r / (r + δ)
  have ha : 0 ≤ a := (div_pos hr h).le
  have hb : 0 ≤ 1 - a := sub_nonneg.mpr ((div_le_one h).mpr (le_add_of_nonneg_right hδ.le))
  refine ⟨a • x, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_left hx ha).trans_eq (div_mul_cancel₀ _ h.ne')
  · rw [dist_eq_norm, show x - a • x = (1 - a) • x by rw [sub_smul, one_smul],
      norm_smul, Real.norm_of_nonneg hb]
    refine (mul_le_mul_of_nonneg_left hx hb).trans_eq ?_
    rw [sub_mul, one_mul, show a * (r + δ) = r from div_mul_cancel₀ _ h.ne', add_sub_cancel_left]

theorem endpoint_distance :
    Tendsto (fun k => hausdorffDist (shape k) (closedBall (0 : ℂ) 1)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hr : 0 < 1 - δ := sub_pos.mpr ((min_le_right _ _).trans_lt (by norm_num))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp radiusExt_uniform δ hδ] with k hk
  have hb (t : ℝ) : |radius k t - 1| < δ := by
    have ht := hk (t : ℂ) (by
      simp only [Complex.ofReal_im, abs_zero]
      exact div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))
    rw [dist_comm, dist_eq_norm, radiusExt_real, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at ht
    exact ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hausdorffDist_nonneg]
  refine lt_of_le_of_lt (hausdorffDist_le_of_mem_dist hδ.le ?_ ?_) hδε
  · intro x hx
    change ‖x‖ ≤ radius k x.arg at hx
    obtain ⟨y, hy, hd⟩ := contract_disk zero_lt_one hδ
      (show ‖x‖ ≤ 1 + δ by linarith [(abs_lt.mp (hb x.arg)).2])
    exact ⟨y, by simpa only [mem_closedBall, dist_zero_right] using hy, hd⟩
  · intro x hx
    rw [mem_closedBall, dist_zero_right] at hx
    obtain ⟨y, hy, hd⟩ := contract_disk hr hδ
      (show ‖x‖ ≤ 1 - δ + δ by rwa [sub_add_cancel])
    refine ⟨y, ?_, hd⟩
    change ‖y‖ ≤ radius k y.arg
    linarith [(abs_lt.mp (hb y.arg)).1]

#print axioms endpoint_distance
end Wigner.Walk
