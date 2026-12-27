module
public import OvalSegmentMean

@[expose] public section

/-! Uniform lower bounds on moving chords. Positivity of the normalized factor
is needed up to the two endpoints. Compactness supplies a single lower bound. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Metric Wigner.Fock Wigner.Strip.Interior
variable {K : Set ℂ} {r : ℝ} {l u : ℝ → ℝ} {G : ℝ → ℂ → ℂ}

private theorem projected_periodic (t : ℝ) : lineProjection (t+2*π) = lineProjection t := by
  funext z
  simp [lineProjection, cos_add_two_pi, sin_add_two_pi]

theorem oval_projection_width (hk : IsCompact K)
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t)) (ho : ∀ t, l t < u t) :
    ∃ D : ℝ, 0 < D ∧ ∀ t, D ≤ u t - l t := by
  have hc : Continuous (Function.uncurry lineProjection) := by
    unfold Function.uncurry lineProjection
    fun_prop
  let w := fun t => sSup (lineProjection t '' K) - sInf (lineProjection t '' K)
  have hw : Continuous w := (hk.continuous_sSup hc).sub (hk.continuous_sInf hc)
  have he (t : ℝ) : w t = u t - l t := by
    unfold w
    rw [hp, csSup_Icc (ho t).le, csInf_Icc (ho t).le]
  have hper : Function.Periodic w (2*π) := by
    intro t
    simp only [w,projected_periodic]
  have hne : (Icc (0:ℝ) (2*π)).Nonempty := nonempty_Icc.mpr (by positivity)
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMinOn hne hw.continuousOn
  refine ⟨w t, (he t).symm ▸ sub_pos.mpr (ho t), ?_⟩
  intro v
  obtain ⟨s,hs,heq⟩ := hper.exists_mem_Ico (by positivity) v 0
  rw [zero_add] at hs
  rw [← he v, heq]
  exact ht (Ico_subset_Icc_self hs)

private theorem projected_factor_continuous (hr : 0 ≤ r) (charts : SegmentJointCharts K r l u G)
    {p : ℝ × ℂ} (hp : p.2 ∈ K) :
    ContinuousAt (fun q : ℝ × ℂ => (G q.1 (lineProjection q.1 q.2)).re) p := by
  obtain ⟨U,V,g,_,_,_,hv,_,hg,_,_,_,_,ht,hx,he⟩ := charts p.1
  let L := fun q : ℝ × ℂ => (lineProjection q.1 q.2 : ℂ)
  have hL : Continuous L := by unfold L lineProjection; fun_prop
  have hs : L p ∈ V := hx p.2 hp (Metric.mem_closedBall_self hr)
  have hm : Continuous (fun q : ℝ × ℂ => ((q.1 : ℂ),L q)) := by fun_prop
  have ha := (hg ((p.1 : ℂ),L p) ⟨ht,hs⟩).continuousAt
  apply (ha.comp (f := fun q : ℝ × ℂ => ((q.1 : ℂ),L q)) hm.continuousAt).re.congr
  filter_upwards [continuous_fst.continuousAt.tendsto.eventually he,
    hL.continuousAt.preimage_mem_nhds (hv.mem_nhds hs)] with q hq hV
  exact congrArg Complex.re (hq.1 hV)

theorem SegmentJointCharts.uniform_positive (charts : SegmentJointCharts K r l u G)
    (hk : IsCompact K) (hne : K.Nonempty) (hr : 0 ≤ r)
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t))
    (hper : Function.Periodic G (2*π))
    (hf : ∀ t, ∀ y : ℝ, y ∈ Icc (l t) (u t) → 0 < (G t y).re) :
    ∃ m : ℝ, 0 < m ∧ ∀ t, ∀ y : ℝ, y ∈ Icc (l t) (u t) → m ≤ (G t y).re := by
  let H := fun q : ℝ × ℂ => (G q.1 (lineProjection q.1 q.2)).re
  have hm : ContinuousOn H (Icc (0:ℝ) (2*π) ×ˢ K) :=
    fun _ hq => (projected_factor_continuous hr charts hq.2).continuousWithinAt
  have hI : (Icc (0:ℝ) (2*π)).Nonempty := nonempty_Icc.mpr (by positivity)
  obtain ⟨p,hp',hmin⟩ := (isCompact_Icc.prod hk).exists_isMinOn (hI.prod hne) hm
  refine ⟨H p,hf p.1 _ ((hp _).subset (mem_image_of_mem _ hp'.2)),?_⟩
  intro t y hy
  rw [← hp] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  have hpz : Function.Periodic (fun s => H (s,z)) (2*π) := by
    intro s
    simp only [H,projected_periodic,hper s]
  obtain ⟨s,hs,heq⟩ := hpz.exists_mem_Ico (by positivity) t 0
  rw [zero_add] at hs
  exact (hmin (show (s,z) ∈ Icc (0:ℝ) (2*π) ×ˢ K from
    ⟨Ico_subset_Icc_self hs,hz⟩)).trans_eq heq.symm

#print axioms oval_projection_width
#print axioms SegmentJointCharts.uniform_positive
end Wigner.Oval
