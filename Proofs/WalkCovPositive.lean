module
public import WalkCovariance
public import WalkPositiveRoot

@[expose] public section

/-!
# Nondegenerate covariance and the inverse positive square root
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 11-17 at e006c634.
-/
noncomputable section
namespace Wigner.Walk
open MeasureTheory Real Filter Topology
variable {K : Set ℂ}

/-- The centered projection in a nonzero direction cannot vanish on an open disk. -/
private theorem projection_nonzero (hi : (interior K).Nonempty) (v : ℂ) (hv : v ≠ 0) :
    ∃ z ∈ interior K, inner ℝ (z - bodyMean K) v ≠ 0 := by
  obtain ⟨z,hz⟩ := hi
  by_cases h : inner ℝ (z - bodyMean K) v = 0
  · have he : ∀ᶠ t : ℝ in 𝓝[>] 0, z + t • v ∈ interior K := by
      have hc : Continuous (fun t : ℝ => z + t • v) := by fun_prop
      exact (hc.continuousAt.continuousWithinAt).eventually
        (isOpen_interior.eventually_mem (by simpa using hz))
    obtain ⟨t,ht,hz'⟩ := (eventually_mem_nhdsWithin.and he).exists
    refine ⟨_, hz', ?_⟩
    rw [add_sub_right_comm, inner_add_left, h, zero_add, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    exact mul_ne_zero (show 0 < t from ht).ne' (pow_ne_zero _ (norm_ne_zero_iff.mpr hv))
  · exact ⟨z,hz,h⟩

theorem bodyCov_pos (hk : IsCompact K) (hp : 0 < volume K)
    (hi : (interior K).Nonempty) (v : ℂ) (hv : v ≠ 0) :
    0 < inner ℝ (bodyCov hk hp v) v := by
  let f := fun z => inner ℝ (z - bodyMean K) v * inner ℝ (z - bodyMean K) v
  have hc : Continuous f := by unfold f; fun_prop
  have hn : 0 ≤ f := fun z => mul_self_nonneg _
  rw [bodyCov_inner, integral_pos_iff_support_of_nonneg hn (bodyLaw_integrable hk hp hc)]
  have ho : IsOpen (Function.support f) := isOpen_ne_fun hc continuous_const
  rw [bodyLaw, smul_apply, smul_eq_mul, Measure.restrict_apply ho.measurableSet]
  refine ENNReal.mul_pos (ENNReal.inv_pos.mpr hk.measure_ne_top).ne' (ne_of_gt ?_)
  apply lt_of_lt_of_le _ (measure_mono (Set.inter_subset_inter Set.Subset.rfl interior_subset))
  apply IsOpen.measure_pos volume (ho.inter isOpen_interior)
  obtain ⟨z,hz,h⟩ := projection_nonzero hi v hv
  exact ⟨z,mul_ne_zero h h,hz⟩

noncomputable def whitening (hk : IsCompact K) (hi : (interior K).Nonempty) :=
  (exists_positive_whitening _ (bodyCov_symmetric hk (volume.measure_pos_of_nonempty_interior hi))
    (bodyCov_pos hk _ hi)).choose

theorem whitening_spec (hk : IsCompact K) (hi : (interior K).Nonempty) (hp : 0 < volume K) :
    (whitening hk hi).toLinearMap.IsPositive ∧
    (whitening hk hi).symm.toLinearMap ^ 2 = bodyCov hk hp ∧
    (whitening hk hi).toLinearMap * bodyCov hk hp *
      LinearMap.adjoint (whitening hk hi).toLinearMap = 1 :=
  (exists_positive_whitening _ (bodyCov_symmetric hk hp) (bodyCov_pos hk hp hi)).choose_spec

#print axioms bodyCov_pos
#print axioms whitening_spec
end Wigner.Walk
