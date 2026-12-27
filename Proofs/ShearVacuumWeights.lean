module
public import ShearVacuumPairLimit
@[expose] public section
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Complex Filter FixedCount Wigner.SupplementPV Set
open scoped Topology Real
variable {a r : ℝ}

theorem partialOdd_major (ha : 0 < a) (hr : 0 < r) (v : ℝ) :
    ∃ u : ℝ → ℝ, Integrable u volume ∧ ∀ j t, ‖partialOdd a r v j t‖ ≤ u t := by
  let B := Icc (-(2*r)) (2*r)
  have hc : Continuous (oddPart a) :=
    continuous_id.div (continuous_const.add (continuous_id.pow 2)) (fun x => by dsimp; positivity)
  let g := B.indicator (fun x => ‖oddPart a x‖)
  have hg : Integrable g volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hc.norm.integrableOn_Icc
  have he {s : ℝ} (hs : 0 < s) (h : s ≤ r) (x : ℝ) : ‖oddRegular a s v x‖ ≤ g x := by
    unfold g
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx,oddRegular,norm_real,Real.norm_eq_abs,abs_mul,abs_mul,
        abs_of_nonneg inverseBump.nonneg,abs_of_nonneg inverseBump.nonneg,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left
        inverseBump.nonneg inverseBump.le_one).trans inverseBump.le_one)
    · have hi : 2*r < |x| := lt_of_not_ge (fun h => hx (abs_le.mp h))
      rw [indicator_of_notMem hx,oddRegular_support hs v a (by linarith : 2*s ≤ |x|),norm_zero]
  refine ⟨fun x => g x + g x,hg.add hg,fun j t => ?_⟩
  rw [partialOdd_formula ha hr]
  exact (norm_sub_le _ _).trans (add_le_add (he hr le_rfl _) (he (scale_pos hr j) (scale_le hr.le j) _))

def windowStep (a r R L x : ℝ) : ℂ := inverseBump (x/r) * stepWeight a R L x
def outerStep (a r R L x : ℝ) : ℂ := (1-(inverseBump (x/r):ℂ)) * stepWeight a R L x

theorem outerStep_limit (ha : 0 < a) (r R : ℝ) {L : ℝ} (hL : L ≠ 0) :
    WeightLimit (fun _ => outerStep a r R L) (outerStep a r R L) := by
  have hi : Integrable (stepWeight a R L) volume := freqCutStep_integrable ha hL R
  have hm : Continuous (outerStep a r R L) := by
    have hw := stepWeight_continuous ha R L
    have hc : Continuous (inverseBump : ℝ → ℝ) := inverseBump.continuous
    unfold outerStep
    fun_prop
  refine ⟨fun _ => hm.aestronglyMeasurable,fun _ => Eventually.of_forall (fun _ => rfl),
    fun t => 2*‖stepWeight a R L t‖,hi.norm.const_mul _,fun _ t => ?_⟩
  rw [outerStep,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  rw [norm_one,norm_real,Real.norm_eq_abs,abs_of_nonneg inverseBump.nonneg]
  linarith [show inverseBump (t/r) ≤ 1 from inverseBump.le_one]

theorem stepApprox_limit (ha : 0 < a) (hr : 0 < r) (R L : ℝ) :
    WeightLimit (stepApprox a r R L) (windowStep a r R L) := by
  have ha' : 0 < a/(2*π) := by positivity
  have hi := (evenRegular_bound ha' r L⁻¹).1
  have hj := (partialOdd_L1 ha' hr L⁻¹).1
  refine ⟨?_,?_,?_⟩
  · intro j
    have hc : Continuous (fun x => (2*(π:ℂ))⁻¹ * plusPhase x R) := by unfold plusPhase; fun_prop
    exact hc.aestronglyMeasurable.mul (hi.aestronglyMeasurable.sub
      (aestronglyMeasurable_const.mul (hj j).aestronglyMeasurable))
  · intro t
    filter_upwards [smallScale_vanish hr (a/(2*π)) L⁻¹ t] with n hn
    rw [windowStep,masked_step ha,stepApprox,partialOdd_formula ha' hr,hn,sub_zero]
  obtain ⟨u,hu,hB⟩ := partialOdd_major ha' hr L⁻¹
  refine ⟨fun t => ‖(2*(π:ℂ))⁻¹‖ * (‖evenRegular (a/(2*π)) r L⁻¹ t‖ + u t),
    (hi.norm.add hu).const_mul _,fun j t => ?_⟩
  have hh : ‖plusPhase t R‖ = 1 := by simp [plusPhase,norm_exp]
  rw [stepApprox,norm_mul,norm_mul,hh,mul_one]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_I,one_mul]
  exact add_le_add le_rfl (hB _ _)

#print axioms stepApprox_limit
#print axioms outerStep_limit
end Flandrin.InverseCutoff
