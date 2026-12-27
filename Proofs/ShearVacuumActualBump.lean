module
public import ShearVacuumScaleSum
public import OpposingGlobalXYTransportDot
@[expose] public section
/-! Identification with the actual even windows in the angular partition. -/
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Complex Wigner.SupplementPV OpposingGlobal Set
open scoped Real ContDiff
variable {u v w : ℝ}

theorem profile_cancelling :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, CancellingBump (profile u v) P := by
  obtain ⟨A,ha,hA⟩ := profile_uniform 0
  obtain ⟨B,_,hB⟩ := profile_uniform 2
  refine ⟨max A B,ha.trans (le_max_left _ _), fun u hu v hv => ?_⟩
  have hs : ContDiff ℝ ∞ (profile u v) :=
    profile_smooth.comp (show ContDiff ℝ ∞ (fun t : ℝ => ((u,v),t)) by fun_prop)
  refine ⟨hs,profile_tail u v,fun t => ?_, fun t => ?_,profile_cancel _ _⟩
  · simpa only [iteratedDeriv_zero] using (hA u hu v hv t).trans (le_max_left A B)
  · simpa only [show 2 = (1:ℕ)+1 from rfl,iteratedDeriv_succ,iteratedDeriv_zero] using
      (hB u hu v hv t).trans (le_max_right A B)

theorem centeredBump_eq (hw : 0 < w) (x : ℝ) :
    centeredBump w hw (2*π*x) = inverseBump (x/(w/(4*π))) := by
  rw [ContDiffBump.apply,ContDiffBump.apply]
  simp only [centeredBump,inverseBump,sub_zero,smul_eq_mul]
  congr 1
  all_goals field_simp
  ring

theorem oddProfile_sum :
    ∃ C : ℝ, ∀ a r v : ℝ, 0 < a → 0 < r → 0 ≤ v → v*r ≤ 1 →
    ∀ μ : ℝ, ∀ s : Finset ℕ,
      (∑ j ∈ s, ‖bumpIntegral (oddProfile a r v j) (μ * scale r j)‖) ≤ C := by
  obtain ⟨P,hP,h⟩ := profile_cancelling
  refine ⟨48*P, fun a r v ha hr hv hvr μ s => cancelling_scale_sum hP s (fun j _ => ?_) μ r⟩
  obtain ⟨hu,hw⟩ := oddProfile_params ha hr hv hvr j
  exact h _ hu _ hw

#print axioms centeredBump_eq
#print axioms oddProfile_sum
end Flandrin.InverseCutoff
