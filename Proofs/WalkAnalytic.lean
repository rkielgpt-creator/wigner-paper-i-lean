module
public import WalkObstruction
public import EndpointCurve
public import EndpointStrip

@[expose] public section

/-!
# Analytic, positively curved witnesses for the finite walk obstruction

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's combined Paper I, walk.tex 165-192 (bp:walkfinite), coordinated
on PR 4, comment 8100242123. This extends WalkObstruction's selection
of an even frequency using Account 5's EndpointCurve and EndpointStrip
for the very same body. The finite test neighborhood, endpoint trial
and disk cap retain their earlier proofs and credits.
-/

noncomputable section
namespace Wigner.Walk
open Wigner.Strip.Endpoint Filter Topology Metric

/-- Any finite family of positive orders passes strictly on a centrally
symmetric convex body as close to the closed unit disk as prescribed.
Its actual frontier has a regular real analytic parametrization of
positive curvature, yet a positive dilation has a spectral value above one. -/
theorem no_finite_walk_test_analytic (I : Finset ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, ∃ hc : IsCompact (shape k), ∃ hi : (interior (shape k)).Nonempty,
      0 < k ∧ Even k ∧ Convex ℝ (shape k) ∧
      (∀ z : ℂ, -z ∈ shape k ↔ z ∈ shape k) ∧
      hausdorffDist (shape k) (closedBall (0 : ℂ) 1) < δ ∧
      frontier (shape k) = Set.range (boundaryCurve k) ∧
      (∀ t : ℝ, AnalyticAt ℝ (fun x => (boundaryCurve k x).re) t ∧
        AnalyticAt ℝ (fun x => (boundaryCurve k x).im) t) ∧
      (∀ t : ℝ,
        let X := fun x => (boundaryCurve k x).re
        let Y := fun x => (boundaryCurve k x).im
        0 < (deriv X t)^2 + (deriv Y t)^2 ∧
        0 < deriv X t * deriv (deriv Y) t - deriv Y t * deriv (deriv X) t) ∧
      (∀ t : ℝ, 0 < radius k t ∧ 0 < polarCurvature k t) ∧
      (∀ m ∈ I, 0 < m → geometricTest (walkLaw (isotropicBody hc hi)) m <
        taylor (2*m^2+1) m) ∧ (∃ s ∈ dilateSpectra hc, 1 < s) := by
  have hc := isCompact_closedBall (0 : ℂ) 1
  have hi : (interior (closedBall (0 : ℂ) 1)).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ one_pos)⟩
  obtain ⟨ε, hε, htests⟩ := finite_test_neighborhood hc hi (convex_closedBall _ _)
    (disk_cap hc) I
  have hd := endpoint_distance.eventually (gt_mem_nhds (lt_min hδ hε))
  have hgeom := boundary_frontier.and (regular_positive_curve.and positive_curvature)
  have hbody := compact_radius.and (convex_radius.and (ball_radius.and endpoint_failure))
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    ((eventually_gt_atTop (0 : ℕ)).and (hd.and (hbody.and hgeom)))
  obtain ⟨hpos, hdist, ⟨hk, hv, hb, hf⟩, hfront, hreg, hcurv⟩ := hn (n+n) (by omega)
  obtain ⟨hd₁, hd₂⟩ := lt_min_iff.mp hdist
  have heven : Even (n+n) := ⟨n, rfl⟩
  have hj : (interior (shape (n+n))).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (closedBall_mem_nhds _ (by norm_num : (0 : ℝ) < 7/8)) hb)⟩
  exact ⟨n+n, hk, hj, hpos, heven, hv, even_symmetry heven, hd₁, hfront,
    boundaryCurve_analytic _, hreg, hcurv, htests _ hk hj hv hd₂, hf hk⟩

#print axioms no_finite_walk_test_analytic
end Wigner.Walk
