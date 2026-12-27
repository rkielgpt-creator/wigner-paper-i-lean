module
public import WalkBodyMap
public import WalkImageLimit
public import WalkWhiteningLimit
public import WalkJointLimit
public import WalkOriginal

@[expose] public section

/-!
# Hausdorff continuity of each finite walk test
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 157-161 at da01ca20.
The normalization and the uniform laws are constructed from the sets.
-/
noncomputable section
namespace Wigner.Walk
open MeasureTheory Real Filter Topology Metric
variable {K : Set ℂ} {S : ℕ → Set ℂ}
    (hk : IsCompact K) (hc : ∀ n, IsCompact (S n))
    (hi : (interior K).Nonempty) (hj : ∀ n, (interior (S n)).Nonempty)
    (hv : Convex ℝ K) (hw : ∀ n, Convex ℝ (S n))
    (hd : Tendsto (fun n => hausdorffDist (S n) K) atTop (𝓝 0))

include hk hc hi hj hv hw hd

theorem tendsto_normalizePoint (z : ℂ) :
    Tendsto (fun n => normalizePoint (hc n) (hj n) z) atTop (𝓝 (normalizePoint hk hi z)) := by
  have he := hi.mono interior_subset
  have hn := fun n => (hj n).mono interior_subset
  have hp := volume.measure_pos_of_nonempty_interior hi
  have hq := fun n => volume.measure_pos_of_nonempty_interior (hj n)
  have ha := tendsto_area hk hc he hn hv hw hd
  obtain ⟨hm,hcov⟩ := tendsto_bodyMoments hk hc hp hq ha (tendsto_set_integral hk hc he hn hv hw hd)
  have ht := tendsto_covDet hk hc hp hq hcov
  have heq {T : Set ℂ} (h : IsCompact T) (i : (interior T).Nonempty) (p : 0 < volume T) :
      normalizeFactor T (whitening h i) = √(π * √(LinearMap.det (bodyCov h p)) /
        (volume T).toReal) :=
    normalizeFactor_of_whitening T _ _ (whitening_spec h i p).2.2
  unfold normalizePoint
  apply Tendsto.smul
  · simp_rw [heq (hc _) (hj _) (hq _), heq hk hi hp]
    exact ((tendsto_const_nhds.mul ht.sqrt).div ha
      (ENNReal.toReal_pos hp.ne' hk.measure_ne_top).ne').sqrt
  · exact tendsto_apply_plane (tendsto_whitening hk hc hi hj hp hq hcov)
      (tendsto_const_nhds.sub hm)

theorem tendsto_normalized_law :
    Tendsto (fun n => uniformPointProb (isotropicBody_volume (hc n) (hj n))) atTop
      (𝓝 (uniformPointProb (isotropicBody_volume hk hi))) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  have h := tendsto_body_image hk hc hi hj hv hw hd
    (fun n => continuous_normalizePoint (hc n) (hj n)) (continuous_normalizePoint hk hi)
    (tendsto_normalizePoint hk hc hi hj hv hw hd) g
  simp_rw [map_normalizePoint] at h
  exact h

theorem tendsto_original_test (m : ℕ) :
    Tendsto (fun n => geometricTest (walkLaw (isotropicBody (hc n) (hj n))) m) atTop
      (𝓝 (geometricTest (walkLaw (isotropicBody hk hi)) m)) :=
  tendsto_geometricTest_of_uniformPointProb _ _ (tendsto_normalized_law hk hc hi hj hv hw hd) m

/-- Every finite family is strictly satisfied eventually near a body obeying the cap.
    There is no bound on the approximants' spectra in the hypotheses. -/
theorem eventually_finite_tests (hb : ∀ s ∈ dilateSpectra hk, s ≤ 1)
    (I : Finset ℕ) :
    ∀ᶠ n in atTop, ∀ m ∈ I, 0 < m →
      geometricTest (walkLaw (isotropicBody (hc n) (hj n))) m < taylor (2*m^2+1) m := by
  apply (eventually_all_finset I).mpr
  intro m _
  by_cases h : 0 < m
  · obtain ⟨hpos,hgap⟩ := original_walk_margin hk hi hb h
    exact ((tendsto_original_test hk hc hi hj hv hw hd m).eventually
      (gt_mem_nhds (sub_pos.mp (hpos.trans_le hgap)))).mono (fun _ hh _ => hh)
  exact Eventually.of_forall (fun _ hp => (h hp).elim)

#print axioms tendsto_normalized_law
#print axioms tendsto_original_test
#print axioms eventually_finite_tests
end Wigner.Walk
