module
public import WignerSteinStreetActualReserveWordIntegralDot
public import WignerSteinStreetActualFullPositivePowerDot
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
/-! Exact measure-preserving coordinate reindex of the reserved outer
block. The fine coordinate is integrated independently of the other
seven, and the eighty untouched inner factors keep their original
parameters. All integrations are actual Lebesgue integrations. -/
noncomputable section
namespace WignerPaperISteinStreet
set_option synthInstance.maxSize 8192
attribute [local instance] realPlaneHaar
open Matrix NormedSpace Complex MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator ComplexConjugate BigOperators ContDiff

def reserveFineOrderDot (axis : Bool) : (ℝ×ℝ) ≃ᵐ (ℝ×ℝ) :=
  if axis then MeasurableEquiv.refl _ else MeasurableEquiv.prodComm

theorem reserveFineOrder_measurePreserving_dot (axis : Bool) :
    MeasurePreserving (reserveFineOrderDot axis) := by
  cases axis
  · exact Measure.measurePreserving_swap
  · exact MeasurePreserving.id volume

def reserveFineReindexDot (axis : Bool) : (ReservedOtherParamDot×ℝ) ≃ᵐ BlockParam :=
  (MeasurableEquiv.prodAssoc :
    ((Fin 3→ℝ×ℝ)×ℝ)×ℝ ≃ᵐ (Fin 3→ℝ×ℝ)×(ℝ×ℝ)).trans
    (((MeasurableEquiv.refl (Fin 3→ℝ×ℝ)).prodCongr (reserveFineOrderDot axis)).trans
      ((MeasurableEquiv.prodComm :
        ((Fin 3→ℝ×ℝ)×(ℝ×ℝ)) ≃ᵐ (ℝ×ℝ)×(Fin 3→ℝ×ℝ)).trans
        (MeasurableEquiv.piFinSuccAbove (fun _:Fin 4=>ℝ×ℝ) 0).symm))

theorem reserveFineReindex_measurePreserving_dot (axis : Bool) :
    MeasurePreserving (reserveFineReindexDot axis) := by
  have hA : MeasurePreserving (MeasurableEquiv.prodAssoc :
      (ReservedOtherParamDot×ℝ) ≃ᵐ (Fin 3→ℝ×ℝ)×(ℝ×ℝ)) :=
    volume_preserving_prodAssoc
  have hB : MeasurePreserving ((MeasurableEquiv.refl (Fin 3→ℝ×ℝ)).prodCongr
      (reserveFineOrderDot axis)) :=
    (MeasurePreserving.id volume).prod (reserveFineOrder_measurePreserving_dot axis)
  have hC : MeasurePreserving (MeasurableEquiv.prodComm :
      ((Fin 3→ℝ×ℝ)×(ℝ×ℝ)) ≃ᵐ (ℝ×ℝ)×(Fin 3→ℝ×ℝ)) :=
    Measure.measurePreserving_swap
  have hD : MeasurePreserving
      ((MeasurableEquiv.piFinSuccAbove (fun _:Fin 4=>ℝ×ℝ) 0).symm) :=
    (volume_preserving_piFinSuccAbove (fun _:Fin 4=>ℝ×ℝ) 0).symm
  exact hD.comp (hC.comp (hB.comp hA))

def reserveFinePairDot (axis : Bool) (other t : ℝ) : ℝ×ℝ :=
  if axis then (other,t) else (t,other)

theorem reserveFineReindex_apply_dot (axis : Bool) (z : ReservedOtherParamDot) (t : ℝ) :
    reserveFineReindexDot axis (z,t)=Fin.cons (reserveFinePairDot axis z.2 t) z.1 := by
  cases axis <;>
    simp [reserveFineReindexDot,reserveFineOrderDot,reserveFinePairDot,
      MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero'] <;> exact ⟨rfl,rfl⟩

def reserveFineWeightDot (axis : Bool) (ψ χ : ℝ→ℂ) (t : ℝ) : ℂ :=
  conj ((if axis then χ else ψ) t)

private theorem block_cons_two (v : ℝ × ℝ) (w : Fin 3 → ℝ × ℝ) :
    (show BlockParam from Fin.cons v w) 2 = w 1 := rfl
private theorem block_cons_three (v : ℝ × ℝ) (w : Fin 3 → ℝ × ℝ) :
    (show BlockParam from Fin.cons v w) 3 = w 2 := rfl

theorem reserveFine_block_weight_dot (axis : Bool) (ψj χj ψk χk : ℝ→ℂ)
    (z : ReservedOtherParamDot) (t : ℝ) :
    blockAmplitudeDot ψj χj ψk χk (reserveFineReindexDot axis (z,t))=
      reserveOtherAmplitudeDot axis ψj χj ψk χk z*reserveFineWeightDot axis ψj χj t := by
  rw [reserveFineReindex_apply_dot]
  cases axis <;>
    simp [reserveFinePairDot,reserveFineWeightDot,blockAmplitudeDot,
      reserveOtherAmplitudeDot,reservePairWeightDot,actualAtomWeightDot,map_mul,
      Fin.cons_zero,Fin.cons_succ,block_cons_two,block_cons_three] <;> ring

theorem reserveFine_block_group_dot (axis : Bool) (e dj hj dk hk : ℝ)
    (z : ReservedOtherParamDot) (t : ℝ) (q : FullParam) :
    groupMul (blockProduct e dj hj dk hk (reserveFineReindexDot axis (z,t)))
      (fullProduct e dj hj dk hk q)=
    groupMul (gammaInv e dj hj (reserveFinePairDot axis z.2 t).1
        (reserveFinePairDot axis z.2 t).2)
      (groupMul (reserveSuffixDot e dj hj dk hk z.1) (fullProduct e dj hj dk hk q)) := by
  rw [reserveFineReindex_apply_dot]
  simp [blockProduct,product4,reserveSuffixDot,Fin.cons_zero,Fin.cons_succ,block_cons_two,block_cons_three,groupMul_assoc]

/-- Continuity and exact compact support of the complete scalar weight,
without using the bounds we are trying to prove. -/
theorem actualAtomWeight_continuous_dot {ψ χ : ℝ→ℂ}
    (hψ : Continuous ψ) (hχ : Continuous χ) (inverse : Bool) :
    Continuous (actualAtomWeightDot inverse ψ χ) := by
  cases inverse
  · exact (hψ.comp continuous_fst).mul (hχ.comp continuous_snd)
  · exact Complex.conjCLE.continuous.comp ((hψ.comp continuous_fst).mul (hχ.comp continuous_snd))

theorem blockAmplitude_continuous_dot {r A : ℝ} {ψj χj ψk χk : ℝ→ℂ}
    (hψj : ScalarCancellationProfileDot r A ψj) (hχj : ScalarCancellationProfileDot r A χj)
    (hψk : ScalarCancellationProfileDot r A ψk) (hχk : ScalarCancellationProfileDot r A χk) :
    Continuous (blockAmplitudeDot ψj χj ψk χk) := by
  have h0 := (actualAtomWeight_continuous_dot hψj.smooth.continuous
    hχj.smooth.continuous true).comp (continuous_apply 0 :
      Continuous (fun p : BlockParam=>p 0))
  have h1 := (actualAtomWeight_continuous_dot hψk.smooth.continuous
    hχk.smooth.continuous false).comp (continuous_apply 1 :
      Continuous (fun p : BlockParam=>p 1))
  have h2 := (actualAtomWeight_continuous_dot hψk.smooth.continuous
    hχk.smooth.continuous true).comp (continuous_apply 2 :
      Continuous (fun p : BlockParam=>p 2))
  have h3 := (actualAtomWeight_continuous_dot hψj.smooth.continuous
    hχj.smooth.continuous false).comp (continuous_apply 3 :
      Continuous (fun p : BlockParam=>p 3))
  exact ((h0.mul h1).mul h2).mul h3

theorem blockAmplitude_support_dot {r A : ℝ} {ψj χj ψk χk : ℝ→ℂ}
    (hψj : ScalarCancellationProfileDot r A ψj) (hχj : ScalarCancellationProfileDot r A χj)
    (hψk : ScalarCancellationProfileDot r A ψk) (hχk : ScalarCancellationProfileDot r A χk) :
    tsupport (blockAmplitudeDot ψj χj ψk χk)⊆Metric.closedBall 0 r := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro p hp
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonempty]
  intro i
  simp only [norm_prod_le_iff,Real.norm_eq_abs]
  fin_cases i
  · constructor
    · by_contra! h; exact hp (by simp [blockAmplitudeDot,actualAtomWeightDot,hψj.vanish (p 0).1 h.le])
    · by_contra! h; exact hp (by simp [blockAmplitudeDot,actualAtomWeightDot,hχj.vanish (p 0).2 h.le])
  · constructor
    · by_contra! h; exact hp (by simp [blockAmplitudeDot,actualAtomWeightDot,hψk.vanish (p 1).1 h.le])
    · by_contra! h; exact hp (by simp [blockAmplitudeDot,actualAtomWeightDot,hχk.vanish (p 1).2 h.le])
  · constructor
    · by_contra! h; exact hp (by simp [blockAmplitudeDot,actualAtomWeightDot,hψk.vanish (p 2).1 h.le])
    · by_contra! h; exact hp (by simp [blockAmplitudeDot,actualAtomWeightDot,hχk.vanish (p 2).2 h.le])
  · constructor
    · by_contra! h; exact hp (by simp [blockAmplitudeDot,actualAtomWeightDot,hψj.vanish (p 3).1 h.le])
    · by_contra! h; exact hp (by simp [blockAmplitudeDot,actualAtomWeightDot,hχj.vanish (p 3).2 h.le])

theorem blockProduct_continuous_dot (e dj hj dk hk : ℝ) :
    Continuous (blockProduct e dj hj dk hk) := by
  have hG : Continuous (fun p : BlockParam=>gammaInv e dj hj (p 0).1 (p 0).2) := by
    exact (gammaInv_pair_continuous e dj hj).comp (continuous_apply 0)
  have hH : Continuous (fun p : BlockParam=>gamma e dk hk (p 1).1 (p 1).2) :=
    (gamma_contDiff_dot e dk hk).continuous.comp (continuous_apply 1)
  have hK : Continuous (fun p : BlockParam=>gammaInv e dk hk (p 2).1 (p 2).2) := by
    exact (gammaInv_pair_continuous e dk hk).comp (continuous_apply 2)
  have hL : Continuous (fun p : BlockParam=>gamma e dj hj (p 3).1 (p 3).2) :=
    (gamma_contDiff_dot e dj hj).continuous.comp (continuous_apply 3)
  have hMul := (actualGroupMul_contDiff_dot 1).continuous
  exact hMul.comp ((hMul.comp ((hMul.comp (hG.prodMk hH)).prodMk hK)).prodMk hL)

def actualCombinedWeightDot (ψj χj ψk χk : ℝ→ℂ) (pq : BlockParam×FullParam) : ℂ :=
  blockAmplitudeDot ψj χj ψk χk pq.1 * fullWordAmplitudeDot ψj χj ψk χk pq.2

def actualCombinedWordDot (e dj hj dk hk : ℝ) (pq : BlockParam×FullParam) : Aug :=
  groupMul (blockProduct e dj hj dk hk pq.1) (fullProduct e dj hj dk hk pq.2)

theorem actualCombinedWord_continuous_dot (e dj hj dk hk : ℝ) :
    Continuous (actualCombinedWordDot e dj hj dk hk) :=
  (actualGroupMul_contDiff_dot 1).continuous.comp
    (((blockProduct_continuous_dot e dj hj dk hk).comp continuous_fst).prodMk
      (((actualFullProduct_contDiff_dot e dj hj dk hk).continuous).comp continuous_snd))

theorem actualCombinedWeight_continuous_dot {r A : ℝ} {ψj χj ψk χk : ℝ→ℂ}
    (hψj : ScalarCancellationProfileDot r A ψj) (hχj : ScalarCancellationProfileDot r A χj)
    (hψk : ScalarCancellationProfileDot r A ψk) (hχk : ScalarCancellationProfileDot r A χk) :
    Continuous (actualCombinedWeightDot ψj χj ψk χk) :=
  ((blockAmplitude_continuous_dot hψj hχj hψk hχk).comp continuous_fst).mul
    ((fullWordAmplitude_contDiff_dot hψj hχj hψk hχk).continuous.comp continuous_snd)

def combinedParamCubeDot (r : ℝ) : Set (BlockParam×FullParam) :=
  Metric.closedBall (0:BlockParam) r ×ˢ Metric.closedBall (0:FullParam) r

theorem combinedParamCube_compact_dot (r : ℝ) : IsCompact (combinedParamCubeDot r) :=
  (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)

theorem actualCombinedWeight_support_dot {r A : ℝ} {ψj χj ψk χk : ℝ→ℂ}
    (hψj : ScalarCancellationProfileDot r A ψj) (hχj : ScalarCancellationProfileDot r A χj)
    (hψk : ScalarCancellationProfileDot r A ψk) (hχk : ScalarCancellationProfileDot r A χk) :
    tsupport (actualCombinedWeightDot ψj χj ψk χk)⊆combinedParamCubeDot r := by
  apply closure_minimal _ (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall)
  intro pq hp
  have hB : pq.1∈Function.support (blockAmplitudeDot ψj χj ψk χk) := by
    intro h0; exact hp (by simp [actualCombinedWeightDot,h0])
  have hF : pq.2∈Function.support (fullWordAmplitudeDot ψj χj ψk χk) := by
    intro h0; exact hp (by simp [actualCombinedWeightDot,h0])
  exact ⟨blockAmplitude_support_dot hψj hχj hψk hχk (subset_closure hB),
    fullWordAmplitude_support_dot hψj hχj hψk hχk (subset_closure hF)⟩

theorem actualCombinedWeight_compact_dot {r A : ℝ} {ψj χj ψk χk : ℝ→ℂ}
    (hψj : ScalarCancellationProfileDot r A ψj) (hχj : ScalarCancellationProfileDot r A χj)
    (hψk : ScalarCancellationProfileDot r A ψk) (hχk : ScalarCancellationProfileDot r A χk) :
    HasCompactSupport (actualCombinedWeightDot ψj χj ψk χk) :=
  (combinedParamCube_compact_dot r).of_isClosed_subset (isClosed_tsupport _)
    (actualCombinedWeight_support_dot hψj hχj hψk hχk)

theorem combinedWordIntegrable_dot {r A : ℝ} {ψj χj ψk χk : ℝ→ℂ}
    (hψj : ScalarCancellationProfileDot r A ψj) (hχj : ScalarCancellationProfileDot r A χj)
    (hψk : ScalarCancellationProfileDot r A ψk) (hχk : ScalarCancellationProfileDot r A χk)
    (e dj hj dk hk : ℝ) {f : Aug→ℂ} (hf : Continuous f) :
    Integrable (fun pq : BlockParam×FullParam=>actualCombinedWeightDot ψj χj ψk χk pq *
      f (actualCombinedWordDot e dj hj dk hk pq)) volume :=
  ((actualCombinedWeight_continuous_dot hψj hχj hψk hχk).mul
    (hf.comp (actualCombinedWord_continuous_dot e dj hj dk hk))).integrable_of_hasCompactSupport
      (actualCombinedWeight_compact_dot hψj hχj hψk hχk).mul_right

/-- The actual positive-power word integral is *exactly* the integral
with the fine outside variable cancelled first. No change of scale or
normalization takes place in this reindexing. -/
theorem reserveWordCoefficient_eq_combined_dot {r A : ℝ} {ψj χj ψk χk : ℝ→ℂ}
    (hψj : ScalarCancellationProfileDot r A ψj) (hχj : ScalarCancellationProfileDot r A χj)
    (hψk : ScalarCancellationProfileDot r A ψk) (hχk : ScalarCancellationProfileDot r A χk)
    (axis : Bool) (e dj hj dk hk : ℝ) {f : Aug→ℂ} (hf : Continuous f) :
    reserveWordCoefficientDot axis e dj hj dk hk ψj χj ψk χk f =
      ∫ pq : BlockParam×FullParam, actualCombinedWeightDot ψj χj ψk χk pq *
        f (actualCombinedWordDot e dj hj dk hk pq) := by
  let F := fun pq : BlockParam×FullParam=>actualCombinedWeightDot ψj χj ψk χk pq *
    f (actualCombinedWordDot e dj hj dk hk pq)
  let E : ((ReservedOtherParamDot×ℝ)×FullParam) ≃ᵐ BlockParam×FullParam :=
    (reserveFineReindexDot axis).prodCongr (MeasurableEquiv.refl FullParam)
  have hE : MeasurePreserving E :=
    (reserveFineReindex_measurePreserving_dot axis).prod (MeasurePreserving.id volume)
  have hI : Integrable F volume := combinedWordIntegrable_dot hψj hχj hψk hχk e dj hj dk hk hf
  have hJ : Integrable (fun ztq=>F (E ztq)) volume :=
    (hE.integrable_comp_emb E.measurableEmbedding).mpr hI
  have hFubini : (∫ pq,F pq) =
      ∫ z : ReservedOtherParamDot,∫ t : ℝ,∫ q : FullParam,
        F (reserveFineReindexDot axis (z,t),q) := by
    calc
      _ = ∫ ztq,F (E ztq) := (hE.integral_comp' F).symm
      _ = ∫ zt : ReservedOtherParamDot×ℝ,∫ q : FullParam,F (E (zt,q)) :=
        integral_prod _ hJ
      _ = _ := integral_prod _ hJ.integral_prod_left
  change _ = ∫ pq,F pq
  rw [hFubini]
  have hInner (z : ReservedOtherParamDot) (t : ℝ) :
      (∫ q : FullParam,F (reserveFineReindexDot axis (z,t),q)) =
        reserveOtherAmplitudeDot axis ψj χj ψk χk z *
        (reserveFineWeightDot axis ψj χj t *
          innerWordCoefficientDot e dj hj dk hk ψj χj ψk χk f z.1
            (reserveFinePairDot axis z.2 t).1 (reserveFinePairDot axis z.2 t).2) := by
    unfold innerWordCoefficientDot
    rw [←integral_const_mul,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with q
    simp only [F,actualCombinedWeightDot,actualCombinedWordDot,reserveFine_block_weight_dot,
      reserveFine_block_group_dot]
    ring
  simp_rw [hInner,integral_const_mul]
  cases axis <;> rfl

#print axioms reserveFineReindex_measurePreserving_dot
#print axioms reserveFineReindex_apply_dot
#print axioms reserveFine_block_weight_dot
#print axioms reserveFine_block_group_dot
#print axioms actualCombinedWord_continuous_dot
#print axioms actualCombinedWeight_support_dot
#print axioms combinedWordIntegrable_dot
#print axioms reserveWordCoefficient_eq_combined_dot
end WignerPaperISteinStreet
