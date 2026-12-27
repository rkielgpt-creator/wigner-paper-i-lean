module
public import OpposingLowActualPartition
public import OpposingRetainedWindow

@[expose] public section

/-! Matching the retained low part in the global positive quadrant.
The two factors here delete the central strip and restrict the detuning
relative to the positive time. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Wigner.Opposing.Tube Flandrin.OpposingGlobal
open Flandrin.OpposingShell Flandrin.InverseCutoff Flandrin.OpposingGlobal.Swap
open scoped ContDiff
variable {e M l L c₀ : ℝ}

def retainedRelativeLow (e M l L c₀ : ℝ) (p : ℝ × ℝ) : ℂ :=
  if 0 < p.1 ∧ 0 < p.2 then
    ((retainedLow M l p * (1-retainedCore e L M p) *
      retainedCut ((p.2-center (shearB e) p.1)/(c₀*p.1)):ℝ):ℂ)
  else 0

theorem actualLow_retained (hM : 1 ≤ M) (hl : 0 < l) (hl' : l ≤ 1/16)
    (hc : 0 < c₀) (hc' : c₀ ≤ 1/24) (p : ℝ × ℝ) :
    actualLow e M (1/2) l L c₀ (fun τ => retainedCut (τ/l)) p = retainedRelativeLow e M l L c₀ p := by
  by_cases hpos : 0 < p.1 ∧ 0 < p.2
  swap
  · simp [actualLow,retainedRelativeLow,hpos]
  by_cases hp : 2*l ≤ p.1
  · have hz := retained_cut_zero (p.1/l) (by
      rw [abs_of_pos (div_pos hpos.1 hl),le_div_iff₀ hl]
      exact hp)
    simp [actualLow,actualFactors,retainedRelativeLow,retainedLow,hpos,hz]
  have hh := actualShell_eq (e:=e) (L:=L) (ψ:=fun τ => retainedCut (τ/l))
    (a:=1/2) (c:=l) hM hpos.1 (by linarith) (by linarith)
    (show 2*p.1*(3*c₀) ≤ l by nlinarith [mul_le_mul_of_nonneg_left hc' hpos.1.le])
    hc (by linarith) hpos.1 hpos.2
  have hz : actualZ 1 = 1 := by
    change retainedShell 1 = 1
    rw [retainedShell,retained_cut_one _ (by norm_num),retained_cut_zero _ (by norm_num),sub_zero]
  rw [actualShell,ite_eq_left hpos,div_self hpos.1.ne',hz,mul_one,mul_one] at hh
  rw [actualLow,retainedRelativeLow,ite_eq_left hpos,ite_eq_left hpos,hh]
  apply congrArg Complex.ofReal
  rw [actualFactors,tubeCoordinate,abs_of_pos hpos.2,retainedLow,retainedTime,retainedCore]
  unfold actualBump retainedCut
  ring

theorem actualLow_block_sum {I : Finset ℤ} {χ : ℝ → ℝ} {j : ℕ}
    (he : 0 < e) (hM : 0 < M) (hM' : 1 ≤ M) (hj : j ≤ 2)
    (hχ : Continuous χ) (hχu : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (hχs : tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e)))
    (hs : ∀ p, ∑ i ∈ I, actualShell e M (1/2) l L c₀ (fun τ => retainedCut (τ/l))
      (dyadic i) p = retainedRelativeLow e M l L c₀ p) :
    ∑ i ∈ I, lowBlocks e hM j χ
      (fun i => actualShell e M (1/2) l L c₀ (fun τ => retainedCut (τ/l)) (dyadic i)) i =
    block 4 e (one_div_pos.mpr hM) M j χ (retainedRelativeLow e M l L c₀) := by
  let A := tubeWeightedAction (globalShearFamily 4 e (one_div_pos.mpr hM)) e (1/M) M j χ
  have hi : Integrable A := weightedPhysicalTube_integrable_four χ he (one_div_pos.mpr hM)
    (by rw [one_div]; exact inv_le_one_of_one_le₀ hM') le_rfl hj hχ hχu
    (fun x hx => by
      by_contra hn
      exact (not_le.mpr hx) (abs_le.mpr (hχs (subset_tsupport χ hn))))
  let m i := actualShell e M (1/2) l L c₀ (fun τ => retainedCut (τ/l)) (dyadic i)
  have hm (i) (_ : i ∈ I) : Integrable (fun p => m i p • A p) := by
    have hψ : Continuous (fun τ : ℝ => retainedCut (τ/l)) :=
      retained_cut_smooth.continuous.comp (continuous_id.div_const l)
    have hx : Measurable (m i) := actualShell_measurable hψ
    refine hi.norm.mono' (hx.aestronglyMeasurable.smul hi.aestronglyMeasurable) ?_
    filter_upwards with p
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (actualShell_bound (fun _ => retained_cut_range _) _)
  change (∑ i ∈ I, ∫ p, m i p • A p) = _
  rw [← integral_finsetSum _ hm,block]
  apply integral_congr_ae
  filter_upwards with p
  rw [← Finset.sum_smul,← hs p]

end Flandrin.OpposingTemporal.Stationary.Low
