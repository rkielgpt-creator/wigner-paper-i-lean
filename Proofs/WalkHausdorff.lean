module
public import WalkInside
public import WalkCovariance
public import Mathlib.Analysis.Convex.Measure

@[expose] public section

/-!
# Integrals on Hausdorff-convergent compact convex sets
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 157-161 at da01ca20.
-/
noncomputable section
namespace Wigner.Walk
open MeasureTheory Filter Topology Metric

variable {K : Set ℂ} {S : ℕ → Set ℂ}
    (hk : IsCompact K) (hc : ∀ n, IsCompact (S n))
    (he : K.Nonempty) (hn : ∀ n, (S n).Nonempty)
    (hv : Convex ℝ K) (hw : ∀ n, Convex ℝ (S n))
    (hd : Tendsto (fun n => hausdorffDist (S n) K) atTop (𝓝 0))

include hk hc he hn hv hw hd in
theorem ae_eventually_mem_iff :
    ∀ᵐ x ∂volume, ∀ᶠ n in atTop, x ∈ S n ↔ x ∈ K := by
  have hb : ∀ᵐ x ∂volume, x ∉ frontier K := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hv.addHaar_frontier volume
  filter_upwards [hb] with x hx
  by_cases h : x ∈ K
  · have hi : x ∈ interior K := by
      by_contra hh
      exact hx ⟨subset_closure h,hh⟩
    filter_upwards [eventually_inside hk hc hn hw hd hi] with n h' using iff_of_true h' h
  · have hp := (hk.isClosed.notMem_iff_infDist_pos he).mp h
    filter_upwards [hd.eventually (gt_mem_nhds hp)] with n h'
    refine iff_of_false (fun hs => ?_) h
    exact (infDist_le_hausdorffDist_of_mem hs
      (hausdorffEDist_ne_top_of_nonempty_of_bounded (hn n) he (hc n).isBounded
        hk.isBounded)).not_gt h'

include hk hc he hn hd in
theorem eventually_ball : ∃ r : ℝ, ∀ᶠ n in atTop, S n ⊆ closedBall 0 r := by
  obtain ⟨r,hr⟩ := hk.isBounded.subset_closedBall 0
  refine ⟨1 + r, ?_⟩
  filter_upwards [hd.eventually (gt_mem_nhds zero_lt_one)] with n h
  intro x hx
  obtain ⟨y,hy,hd'⟩ := exists_dist_lt_of_hausdorffDist_lt hx h
    (hausdorffEDist_ne_top_of_nonempty_of_bounded (hn n) he (hc n).isBounded hk.isBounded)
  exact mem_closedBall.mpr ((dist_triangle x y 0).trans
    (add_le_add hd'.le (mem_closedBall.mp (hr hy))))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
include hk hc he hn hv hw hd

theorem tendsto_moving_integral (f : ℂ → E) (F : ℕ → ℂ → E)
    (hm : ∀ n, Continuous (F n)) (hl : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (f z)))
    (g : ℂ → ℝ) (hg : Continuous g) (hb : ∀ n z, ‖F n z‖ ≤ g z) :
    Tendsto (fun n => ∫ z in S n, F n z) atTop (𝓝 (∫ z in K, f z)) := by
  obtain ⟨r,hr⟩ := eventually_ball hk hc he hn hd
  simp_rw [← integral_indicator (hc _).measurableSet, ← integral_indicator hk.measurableSet]
  apply tendsto_integral_filter_of_dominated_convergence ((closedBall (0:ℂ) r).indicator g)
  · exact Eventually.of_forall fun n =>
      (hm n).aestronglyMeasurable.indicator (hc n).measurableSet
  · filter_upwards [hr] with n h
    apply ae_of_all
    intro z
    by_cases hz : z ∈ S n
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (h hz)]
      exact hb n z
    rw [Set.indicator_of_notMem hz, norm_zero]
    exact Set.indicator_nonneg (fun x _ => (norm_nonneg _).trans (hb n x)) _
  · exact (integrable_indicator_iff measurableSet_closedBall).mpr
      (hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  · filter_upwards [ae_eventually_mem_iff hk hc he hn hv hw hd] with z hz
    by_cases h : z ∈ K
    · rw [Set.indicator_of_mem h]
      apply (hl z).congr'
      filter_upwards [hz] with n hh using (Set.indicator_of_mem (hh.mpr h) _).symm
    rw [Set.indicator_of_notMem h]
    apply tendsto_const_nhds.congr'
    filter_upwards [hz] with n hh using (Set.indicator_of_notMem (mt hh.mp h) _).symm

theorem tendsto_set_integral (f : ℂ → E) (hf : Continuous f) :
    Tendsto (fun n => ∫ z in S n, f z) atTop (𝓝 (∫ z in K, f z)) :=
  tendsto_moving_integral hk hc he hn hv hw hd f (fun _ => f) (fun _ => hf)
    (fun _ => tendsto_const_nhds) _ hf.norm (fun _ _ => le_rfl)

theorem tendsto_area :
    Tendsto (fun n => (volume (S n)).toReal) atTop (𝓝 (volume K).toReal) := by
  simpa only [setIntegral_const, smul_eq_mul, mul_one, measureReal_def] using
    tendsto_set_integral hk hc he hn hv hw hd (fun _ => (1:ℝ)) continuous_const

#print axioms ae_eventually_mem_iff
#print axioms tendsto_moving_integral
#print axioms tendsto_area
end Wigner.Walk
