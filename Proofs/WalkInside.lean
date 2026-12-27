module
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

/-!
# Interior points under Hausdorff convergence

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 157-161 at da01ca20.
-/

namespace Wigner.Walk
open Filter Topology Metric

/-- A closed ball about an interior point gives a uniform tolerance.
If a convex approximant misses the center, its nearest point separates
the approximant from the far end of a radius of the ball. -/
theorem eventually_inside {K : Set ℂ} {S : ℕ → Set ℂ} (hk : IsCompact K)
    (hc : ∀ n, IsCompact (S n)) (hn : ∀ n, (S n).Nonempty) (hv : ∀ n, Convex ℝ (S n))
    (hd : Tendsto (fun n => hausdorffDist (S n) K) atTop (𝓝 0))
    {x : ℂ} (hx : x ∈ interior K) : ∀ᶠ n in atTop, x ∈ S n := by
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  filter_upwards [hd.eventually (gt_mem_nhds hr)] with n hdist
  by_contra hmiss
  obtain ⟨v, hvs, hmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex (hn n) (hc n).isComplete (hv n) x
  have hpos : 0 < ‖x - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hmiss (h.symm ▸ hvs))
  let y := x + (r / ‖x - v‖) • (x - v)
  have hy : y ∈ K := by
    apply hball
    rw [mem_closedBall, dist_eq_norm, show y - x = (r / ‖x - v‖) • (x - v) from
      add_sub_cancel_left _ _, norm_smul, Real.norm_of_nonneg (div_pos hr hpos).le,
      div_mul_cancel₀ _ hpos.ne']
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded (hn n) ⟨x, interior_subset hx⟩
    (hc n).isBounded hk.isBounded
  obtain ⟨w, hws, hw⟩ := exists_dist_lt_of_hausdorffDist_lt' hy hdist hfin
  have hsep := (norm_eq_iInf_iff_real_inner_le_zero (hv n) hvs).mp hmin w hws
  rw [dist_comm, dist_eq_norm] at hw
  have hlt := (real_inner_le_norm (x - v) (y - w)).trans_lt (mul_lt_mul_of_pos_left hw hpos)
  rw [show y - w = (x - v) + (r / ‖x - v‖) • (x - v) - (w - v) by unfold y; abel,
    inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    sq, ← mul_assoc, div_mul_cancel₀ _ hpos.ne'] at hlt
  nlinarith

#print axioms eventually_inside
end Wigner.Walk
