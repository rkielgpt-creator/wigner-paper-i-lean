module
public import OpposingSmallArea
public import ShearVacuumInvariance

@[expose] public section

/-! Prop. 6.1, small output. Keep the actual scalar weight on the full
low shell. The restricted measure retains the temporal area factor q². -/
noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Set InverseCutoff OpposingGlobal OpposingGlobal.Swap
open Wigner.Opposing.Tube

variable {ε M q γ₀ : ℝ} {m : ℝ × ℝ → ℂ} {j : ℕ} {χ : ℝ → ℝ}

def lowWeight (ε M : ℝ) (j : ℕ) (χ : ℝ → ℝ) (m : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :=
  m p * (χ (tubeCoordinate ε p) : ℂ) * tubeWeight ε (1/M) p.1 p.2 M j

theorem lowWeight_bound (hj : j ≤ 2) (hχ : Continuous χ)
    (hs : tsupport χ ⊆ Icc (-(1/(16*shearB ε))) (1/(16*shearB ε))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, 1 ≤ M → ∀ m : ℝ × ℝ → ℂ,
      (∀ p, ‖m p‖ ≤ 1) → ∀ p, ‖lowWeight ε M j χ m p‖ ≤ C := by
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := -(1/(16*shearB ε))) (b := 1/(16*shearB ε))).exists_bound_of_continuousOn
    hχ.continuousOn
  have hD := fixedTubeWeightConstant_nonneg ε 1 1
  refine ⟨|K| * fixedTubeWeightConstant ε 1 1,by positivity,?_⟩
  intro M hM m hm p
  by_cases hz : χ (tubeCoordinate ε p) = 0
  · simp only [lowWeight,hz,Complex.ofReal_zero,mul_zero,zero_mul,norm_zero]
    positivity
  have ha := hs (subset_tsupport χ hz)
  have hc : absoluteTubeCond ε (1/(16*shearB ε)) p := abs_le.mpr ha
  have hp := zero_lt_one.trans_le hM
  have hw := weightedTube_linear_decay (R := M) (one_div_pos.mpr hp)
    (one_div_le_one_div_of_le one_pos hM |>.trans_eq (by norm_num)) le_rfl hj p hc
  have he : fixedTubeWeightConstant ε (1/M) M = fixedTubeWeightConstant ε 1 1 := by
    rw [fixedTubeWeightConstant,fixedTubeWeightConstant,div_mul_cancel₀ _ hp.ne',one_mul]
  rw [he] at hw
  rw [lowWeight,norm_mul,norm_mul,Complex.norm_real]
  have hχ' := (hK _ ha).trans (le_abs_self K)
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (abs_nonneg _)
  · exact (mul_le_of_le_one_left (norm_nonneg _) (hm p)).trans hχ'
  · exact hw.trans (mul_le_of_le_one_right hD
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (abs_nonneg _))))

theorem LowMask.apply_block (hm : LowMask (paperB ε) q γ₀ m)
    (hε : 0 < ε) (hM : 0 < M) (hq : 0 < q) (hq' : q ≤ 1) (hg : γ₀ ≤ 1)
    (hχ : Continuous χ) (j : ℕ) (L : PhysOp 4 →L[ℂ] ℂ) :
    L (block 4 ε (one_div_pos.mpr hM) M j χ m) =
      ∫ u : Function.support m, lowWeight ε M j χ m u *
        L (globalShearFamily 4 ε (one_div_pos.mpr hM) u) ∂maskMeasure m := by
  let A := tubeWeightedAction (globalShearFamily 4 ε (one_div_pos.mpr hM)) ε (1/M) M j χ
  have hc : Continuous A := weightedPhysicalTube_continuous 4 hε (one_div_pos.mpr hM) M j hχ
  have ht : IntegrableOn A (Function.support m) volume :=
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (hm.subset (paperB_pos ε) hq hq' hg)
  have hi : IntegrableOn (fun p => m p • A p) (Function.support m) volume := by
    refine ht.norm.mono' (hm.measurable.aestronglyMeasurable.smul hc.aestronglyMeasurable) ?_
    exact ae_of_all _ (fun p => by
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hm.bound p))
  have h0 (p : ℝ × ℝ) (hp : p ∉ Function.support m) : m p • A p = 0 := by
    rw [Function.notMem_support.mp hp]
    exact _root_.zero_smul ℂ (A p)
  change L (∫ p, m p • A p) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0,← L.integral_comp_comm hi,
    ← integral_subtype_comap (measurableSet_support hm.measurable)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [A,tubeWeightedAction,map_smul,smul_eq_mul,lowWeight,mul_assoc]

#print axioms lowWeight_bound
#print axioms LowMask.apply_block
end Flandrin.OpposingCutoff.Small
