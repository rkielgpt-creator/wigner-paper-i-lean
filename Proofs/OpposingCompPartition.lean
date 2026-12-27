module
public import OpposingCompRawBand
public import OpposingShellAnnuli

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {a b : ℝ} {w : ℕ} {x : ℝ} {i : ℤ}

theorem whole_set : x ∈ wholeSet i ↔ |x| ∈ Ico (dyadic (-i)) (dyadic (-i+1)) := by
  change (1 ≤ |x| * dyadic i ∧ |x| * dyadic i < 2) ↔ _
  have h₁ : dyadic (-i) = 1/dyadic i := by rw [one_div,dyadic,dyadic,zpow_neg]
  have h₂ : dyadic (-i+1) = 2/dyadic i := by
    rw [dyadic,dyadic,zpow_add₀ (by norm_num),zpow_neg,zpow_one,mul_comm,div_eq_mul_inv]
  rw [mem_Ico,h₁,h₂,div_le_iff₀ (dyadic_pos _),lt_div_iff₀ (dyadic_pos _)]

theorem frequency_partition : Partition (volume : Measure ℝ) wholeSet := by
  refine ⟨fun i => measurableSet_Ico.preimage
    (show Measurable (fun x : ℝ => |x| * dyadic i) by fun_prop),?_,?_⟩
  · have he {i j : ℤ} (h : j < i) : Disjoint (wholeSet i) (wholeSet j) := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      have hi : dyadic (-i+1) ≤ dyadic (-j) :=
        zpow_le_zpow_right₀ (by norm_num) (show -i+1 ≤ -j by omega)
      exact ((whole_set.mp hx).2.trans_le (hi.trans (whole_set.mp hy).1)).false
    intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact (he h).symm
    exact he h
  · filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with x hx
    obtain ⟨i,hi⟩ := exists_mem_Ico_zpow (abs_pos.mpr hx) (by norm_num : (1:ℝ) < 2)
    refine Set.mem_iUnion.mpr ⟨-i,whole_set.mpr ?_⟩
    rw [neg_neg]
    exact hi

theorem whole_resolution (i : ℤ) (f : Data ℝ) :
    HasSum (fun k => freqOp (wholeBand (i+k)) f) f := by
  have h := (frequency_partition.resolution (pl ℝ f)).mapL
    (pl ℝ).symm.toLinearIsometry.toContinuousLinearMap
  have he : HasSum (fun j => freqOp (wholeBand j) f) f := by
    have heq : (pl ℝ).symm.toLinearIsometry.toContinuousLinearMap (pl ℝ f) = f :=
      (pl ℝ).symm_apply_apply _
    rw [heq] at h
    exact h
  exact (Equiv.addLeft i).hasSum_iff.mpr he

theorem whole_bessel (k : ℤ) : Bessel (fun i => freqOp (wholeBand (i+k))) 1 := by
  refine ⟨zero_le_one,?_⟩
  intro I f
  have h := frequency_partition.bessel.square (I.image (fun i => i+k)) (pl ℝ f)
  rw [Finset.sum_image (show Function.Injective (fun i : ℤ => i+k) from
    fun _ _ => add_right_cancel).injOn,(pl ℝ).norm_map] at h
  refine le_trans (Finset.sum_le_sum ?_) h
  intro i _
  rw [← (pl ℝ).norm_map (freqOp _ f)]
  unfold freqOp
  rw [Symbol.apply_cutoff]
  exact le_rfl

theorem near_bessel (ha : 0 < a) (hb : b ≤ a*2^w) :
    Bessel (fun i => freqOp (nearBand a b i)) (overlapFactor w) := by
  have h : Shells (fun i => nearBand a b (-i)) (fun x => |x|) a 2 w := by
    intro i x hx
    have hi : |x| * dyadic (-i) ∈ Icc a b := by
      by_contra hn
      exact hx (Set.indicator_of_notMem (show x ∉ nearSet a b (-i) from hn) (fun _ => (1:ℂ)))
    rw [dyadic,zpow_neg,← div_eq_mul_inv] at hi
    have hp := dyadic_pos i
    refine ⟨(le_div_iff₀ hp).mp hi.1,?_⟩
    exact ((div_le_iff₀ hp).mp hi.2).trans
      ((mul_le_mul_of_nonneg_right hb hp.le).trans_eq (by unfold dyadic; ring))
  have h' := (h.overlap ha (by norm_num)).analysis (pl ℝ)
  simpa only [neg_neg,freqOp] using h'.reindex (u:=Neg.neg) neg_injective

end Flandrin.OpposingTemporal.Stationary.Low.Comparable

