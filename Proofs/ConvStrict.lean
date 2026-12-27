module
public import Conv
public import Slab
public import Strict

@[expose] public section
namespace Flandrin
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped Topology BigOperators
noncomputable section
theorem delayed_strict {d:ℕ} (a:Fin (d+1)→ℝ) (ha:∀i,0<a i) (f:ℝ→ℝ) (hf:Continuous f)
    (hb:∀t,0≤t → |f t|≤1) (hs:∀ᶠ t in 𝓝[>] (0:ℝ), |f t|<1) (R:ℝ) (hR:0<R) :
    |delayed a f R|<delayed a (fun _=>1) R := by
  letI (i:Fin (d+1)) : IsProbabilityMeasure (expMeasure (a i)) := isProbabilityMeasure_expMeasure (ha i)
  letI : IsProbabilityMeasure (expVector a) := by unfold expVector; infer_instance
  let A (x:Fin (d+1)→ℝ) : ℝ := if sumLaw x<R then 1 else 0
  let F (x:Fin (d+1)→ℝ) : ℝ := if sumLaw x<R then f (R-sumLaw x) else 0
  have hA : Integrable A (expVector a) := (integrable_const 1).indicator (measurableSet_lt sumLaw_meas measurable_const)
  have hB (x) : |F x|≤A x := by
    dsimp [F,A]; split_ifs with hx
    · exact hb _ (sub_nonneg.mpr hx.le)
    · simp
  have hF : Integrable F (expVector a) := hA.mono'
    (((hf.measurable.comp (measurable_const.sub sumLaw_meas)).ite (measurableSet_lt sumLaw_meas measurable_const) measurable_const).aestronglyMeasurable)
    (Eventually.of_forall hB)
  obtain ⟨ε,hε,hstrict⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  change 0<ε at hε
  let v := min (R/2) (ε/2)
  have hv : 0<v := lt_min (by linarith) (by linarith)
  have hvR : v≤R/2 := min_le_left _ _
  have hvε : v≤ε/2 := min_le_right _ _
  have hp : 0 < ∫ x,A x-‖F x‖ ∂expVector a := by
    apply (integral_pos_iff_support_of_nonneg (fun x=>sub_nonneg.mpr (hB x)) (hA.sub hF.norm)).mpr
    apply lt_of_lt_of_le (sum_open_slab_pos a ha (R-v) R (by linarith) (by linarith))
    apply measure_mono
    intro x hx
    change R-v<sumLaw x ∧ sumLaw x<R at hx
    have hy : |f (R-sumLaw x)|<1 := hstrict ⟨by linarith [hx.2],by linarith [hx.1]⟩
    change A x-‖F x‖≠0
    simpa [A,F,hx.2,Real.norm_eq_abs] using (sub_pos.mpr hy).ne'
  rw [integral_sub hA hF.norm] at hp
  exact lt_of_le_of_lt (norm_integral_le_integral_norm F) (sub_pos.mp hp)
#print axioms delayed_strict
end
end Flandrin
