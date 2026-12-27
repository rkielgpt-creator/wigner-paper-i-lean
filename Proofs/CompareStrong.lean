module
public import ComparePhysical

@[expose] public section

/-! Strong continuity near the origin follows from the graph
Lipschitz estimate and density of the packet span. -/
noncomputable section
namespace Flandrin.Graph
open Filter Matrix Metric Set
open scoped Topology Matrix.Norms.Operator
variable {d : ℕ} {hd : 0 < d}

theorem embed_dense_range (hd : 0 < d) : DenseRange (embed hd) := by
  apply (packet_span_dense d).mono
  intro F hF
  change F ∈ Submodule.span ℂ (range (@packetLp d)) at hF
  induction hF using Submodule.span_induction with
  | mem _ h =>
      obtain ⟨z,rfl⟩ := h
      exact ⟨_,embed_packet hd z⟩
  | zero => exact ⟨0,map_zero _⟩
  | add _ _ _ _ hx hy =>
      obtain ⟨x,rfl⟩ := hx
      obtain ⟨y,rfl⟩ := hy
      exact ⟨x+y,map_add _ _ _⟩
  | smul c _ _ hx =>
      obtain ⟨x,rfl⟩ := hx
      refine ⟨c • x,?_⟩
      simp only [embed_apply,map_smul]
      exact (FixedCount.Oscillator.supplementBargmannEquivDot d).symm.map_smul c
        (Wigner.SupplementPV.oscillatorGraphEmbeddingDot d hd x)

variable {E : Type*} [TopologicalSpace E] {L : E → Mat d} {p : E}

theorem LineBody.strong_graph (h : LineBody hd) (hc : ContinuousAt L p)
    (hs : ∀ᶠ x in 𝓝 p, (L x).IsSymm) (hi : IsUnit (1-paperJ d * L p).det)
    (v : FockH d) : ContinuousAt (fun x => physical (L x) (embed hd v)) p := by
  obtain ⟨r,C,hr,hb⟩ := h.lipschitz hi v
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh : Tendsto (fun x => C * ‖L x - L p‖) (𝓝 p) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hc.tendsto).const_mul C
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hh
  filter_upwards [hc.eventually (ball_mem_nhds _ hr),hs] with x hx hs'
  exact hb _ hx _ (mem_ball_self hr) hs' hs.self_of_nhds

theorem LineBody.strong (h : LineBody hd) (hc : ContinuousAt L p)
    (hs : ∀ᶠ x in 𝓝 p, (L x).IsSymm) (hi : IsUnit (1-paperJ d * L p).det)
    (v : PhysicalH d) : ContinuousAt (fun x => physical (L x) v) p := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨w,hw⟩ := Metric.denseRange_iff.mp (embed_dense_range hd) v (ε/3) (by positivity)
  have ht := Metric.tendsto_nhds.mp (h.strong_graph hc hs hi w).tendsto (ε/3) (by positivity)
  filter_upwards [ht] with x hx
  calc
    _ ≤ dist (physical (L x) v) (physical (L x) (embed hd w)) +
        dist (physical (L x) (embed hd w)) (physical (L p) (embed hd w)) +
        dist (physical (L p) (embed hd w)) (physical (L p) v) :=
      dist_triangle4 _ _ _ _
    _ < ε := by
      rw [(physical (L x)).isometry.dist_eq,(physical (L p)).isometry.dist_eq,
        dist_comm (embed hd w)]
      linarith

#print axioms LineBody.strong
end Flandrin.Graph
