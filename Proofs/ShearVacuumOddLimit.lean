module
public import ShearVacuumDyadic
@[expose] public section
/-! L¹ convergence at arbitrary positive damping, without uniform
absolute-value summation as damping decreases. -/
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Complex Wigner.SupplementPV Set Filter
open scoped Topology
variable {a r v : ℝ}

theorem oddRegular_cont (ha : 0 < a) (r v : ℝ) : Continuous (oddRegular a r v) := by
  have hc : Continuous (inverseBump : ℝ → ℝ) := inverseBump.continuous
  have ho : Continuous (oddPart a) :=
    continuous_id.div (continuous_const.add (continuous_id.pow 2)) (fun x => by dsimp; positivity)
  unfold oddRegular
  fun_prop

theorem oddRegular_support (hr : 0 < r) (v a : ℝ) {x : ℝ} (hx : 2*r ≤ |x|) :
    oddRegular a r v x = 0 := by
  have h : 2 ≤ |x/r| := by rw [abs_div,abs_of_pos hr,le_div_iff₀ hr]; exact hx
  simp [oddRegular,bump_zero h]

theorem oddRegular_integrable (ha : 0 < a) (hr : 0 < r) (v : ℝ) :
    Integrable (oddRegular a r v) volume := by
  apply (oddRegular_cont ha r v).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=-(2*r)) (b:=2*r))
  intro x hx
  exact abs_le.mp (le_of_not_gt fun h => hx (oddRegular_support hr v a h.le))

theorem smallScale_vanish (hr : 0 < r) (a v x : ℝ) :
    ∀ᶠ n in atTop, oddRegular a (scale r n) v x = 0 := by
  by_cases h : x=0
  · exact Eventually.of_forall fun n => by simp [h,oddRegular,oddPart]
  have ht : Tendsto (fun n => 2*scale r n) atTop (𝓝 0) := by
    simpa only [scale,mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
       (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul r).const_mul 2
  filter_upwards [ht.eventually (gt_mem_nhds (abs_pos.mpr h))] with n hn
  exact oddRegular_support (scale_pos hr n) v a (le_of_lt hn)

theorem partialOdd_L1 (ha : 0 < a) (hr : 0 < r) (v : ℝ) :
    (∀ n, Integrable (partialOdd a r v n) volume) ∧
    Tendsto (fun n => ∫ x, ‖partialOdd a r v n x - oddRegular a r v x‖) atTop (𝓝 0) := by
  have hi := oddRegular_integrable ha hr v
  have hn (n) := oddRegular_integrable ha (scale_pos hr n) v
  have hh (n) : partialOdd a r v n = oddRegular a r v - oddRegular a (scale r n) v :=
    funext (partialOdd_formula ha hr v n)
  refine ⟨fun n => by rw [hh]; exact hi.sub (hn n),?_⟩
  simp_rw [partialOdd_formula ha hr,sub_sub_cancel_left,norm_neg]
  have hc : Continuous (oddPart a) :=
    continuous_id.div (continuous_const.add (continuous_id.pow 2)) (fun x => by dsimp; positivity)
  let B := Icc (-(2*r)) (2*r)
  have hb : Integrable (B.indicator (fun x => ‖oddPart a x‖)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (hc.norm.integrableOn_Icc)
  rw [← integral_zero ℝ ℝ (μ:=volume)]
  apply tendsto_integral_of_dominated_convergence _ (fun n => (hn n).norm.aestronglyMeasurable) hb
  · intro n
    filter_upwards with x
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx,oddRegular,norm_real,Real.norm_eq_abs,abs_mul,abs_mul,
        abs_of_nonneg inverseBump.nonneg,abs_of_nonneg inverseBump.nonneg,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left
        inverseBump.nonneg inverseBump.le_one).trans inverseBump.le_one)
    · have he : 2*r < |x| := lt_of_not_ge (fun h => hx (abs_le.mp h))
      rw [indicator_of_notMem hx,oddRegular_support (scale_pos hr n) v a
        (by linarith [scale_le hr.le n] : 2*scale r n ≤ |x|),norm_zero]
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [smallScale_vanish hr a v x] with n hn'
    simp [hn']

#print axioms partialOdd_L1
end Flandrin.InverseCutoff
