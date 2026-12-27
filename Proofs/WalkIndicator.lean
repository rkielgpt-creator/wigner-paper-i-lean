module
public import WalkRescale

@[expose] public section

/-!
# Norm continuity of the dilated planar indicator

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 112-116 at 5460dd1c. For compact masks the area formula
and outer regularity give continuity without a boundary hypothesis.
-/

noncomputable section
namespace Wigner.Walk
open MeasureTheory Filter
open scoped ENNReal Topology Pointwise symmDiff

/-- Once an open set tightly covers a dilation, it also covers nearby
dilations by compactness. Their areas vary continuously, so the excess
area of this common cover stays small. -/
theorem tendsto_volume_symmetric_difference_scale {K : Set ℂ} (hk : IsCompact K) (a : ℝ) :
    Tendsto (fun b : ℝ => volume ((b • K) ∆ (a • K))) (𝓝 a) (𝓝 0) := by
  have hvol : Continuous (fun b : ℝ => volume (b • K)) := by
    simp only [Measure.addHaar_smul]
    exact (ENNReal.continuous_mul_const hk.measure_lt_top.ne).comp
      (ENNReal.continuous_ofReal.comp (continuous_pow _).abs)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨U, haU, hopen, hU⟩ := (hk.smul a).exists_isOpen_lt_add (μ := volume)
    (ε := ε / 2) (by simp [hε.ne'])
  have hsub : ∀ᶠ b : ℝ in 𝓝 a, b • K ⊆ U := by
    simp only [Set.smul_set_subset_iff]
    apply hk.eventually_forall_of_forall_eventually
    intro z hz
    exact continuous_smul.continuousAt (hopen.mem_nhds (haU (Set.smul_mem_smul_set hz)))
  filter_upwards [hsub, ((hvol.add continuous_const).tendsto a).eventually
    (lt_mem_nhds hU)] with b hbU hb
  rw [← ENNReal.add_halves ε]
  refine (measure_symmDiff_le _ U _).trans ?_
  rw [symmDiff_of_le hbU, symmDiff_of_ge haU]
  exact add_le_add
    ((measure_sdiff_le_iff_le_add (hk.smul b).measurableSet.nullMeasurableSet hbU
      (hk.smul b).measure_lt_top.ne).2 hb.le)
    ((measure_sdiff_le_iff_le_add (hk.smul a).measurableSet.nullMeasurableSet haU
      (hk.smul a).measure_lt_top.ne).2 hU.le)

/-- Dilation of a compact planar indicator is norm continuous in complex L². -/
theorem continuous_indicator_scale {K : Set ℂ} (hk : IsCompact K) :
    Continuous (fun b : ℝ => indicatorConstLp (μ := volume) 2
      (scaled_compact hk b).measurableSet (scaled_compact hk b).measure_lt_top.ne (1 : ℂ)) :=
  continuous_indicatorConstLp_set (by norm_num) (tendsto_volume_symmetric_difference_scale hk)

#print axioms tendsto_volume_symmetric_difference_scale
#print axioms continuous_indicator_scale
end Wigner.Walk
