module
public import WalkNeighborhood
public import WalkDiskCap
public import WalkEndpointDist
public import WalkEndpointRay

@[expose] public section

/-!
# No finite family of walk tests detects the cap
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 149-164 at cfa6ea03. The witnesses are Account 5's endpoint
examples, with the disk estimate supplied by the positive strip theorem.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Strip.Endpoint Filter Topology Metric

/-- Even arbitrarily close to the disk, there are centrally symmetric convex
bodies passing every selected positive order strictly and violating the cap. -/
theorem no_finite_walk_test (I : Finset ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, ∃ hc : IsCompact (shape k), ∃ hi : (interior (shape k)).Nonempty,
      Convex ℝ (shape k) ∧ (∀ z : ℂ, -z ∈ shape k ↔ z ∈ shape k) ∧
      hausdorffDist (shape k) (closedBall (0:ℂ) 1) < δ ∧
      (∀ m ∈ I, 0 < m → geometricTest (walkLaw (isotropicBody hc hi)) m <
        taylor (2*m^2+1) m) ∧ (∃ s ∈ dilateSpectra hc, 1 < s) := by
  have hc := isCompact_closedBall (0:ℂ) 1
  have hi : (interior (closedBall (0:ℂ) 1)).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ one_pos)⟩
  obtain ⟨ε,hε,h⟩ := finite_test_neighborhood hc hi (convex_closedBall _ _)
    (disk_cap hc) I
  have hd := endpoint_distance.eventually (gt_mem_nhds (lt_min hδ hε))
  obtain ⟨n,hn⟩ := eventually_atTop.mp
    (hd.and (compact_radius.and (convex_radius.and (ball_radius.and endpoint_failure))))
  obtain ⟨hd',hk,hv,hb,hf⟩ := hn (n+n) (by omega)
  obtain ⟨hd₁,hd₂⟩ := lt_min_iff.mp hd'
  have hj : (interior (shape (n+n))).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (closedBall_mem_nhds _ (by norm_num : (0:ℝ) < 7/8)) hb)⟩
  exact ⟨n+n,hk,hj,hv,even_symmetry ⟨n,rfl⟩,hd₁,h _ hk hj hv hd₂,hf hk⟩

#print axioms no_finite_walk_test
end Wigner.Walk
