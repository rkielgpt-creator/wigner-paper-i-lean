module
public import StreetMode
public import WignerSteinStreetActualMaskOperatorDot
public import WignerSteinStreetRawL2ShiftDot

@[expose] public section
/-! Literal finite counted array kernel for the author's ambient
six-dimensional Haar × Lebesgue space. The raw scalar integral is
identified with the actual integrated L² operator by the independently
constructed raw-shift theorem, not a pointwise evaluation of an L²
equivalence class. -/
noncomputable section
namespace Flandrin.Graph.MatrixStreet
set_option synthInstance.maxSize 8192
open WignerPaperISteinStreet Wigner.SupplementPV MeasureTheory Matrix Complex Set
open scoped ComplexConjugate Flandrin.Graph.MatrixStreet Matrix Matrix.Norms.Operator ENNReal BigOperators

def actualNormalizedMaskGroupDot (s : Finset MaskIndex) (ι : MaskIndex→MaskIndex)
    (c e : ℝ) (p : MaskPoint s) : AmbientUnitDot :=
  actualAtomGroupDot false c e (actualDyadicScaleDot (ι p.1).1)
    (actualDyadicScaleDot (ι p.1).2) p.2

theorem actualNormalizedMaskGroup_continuous_dot (s : Finset MaskIndex)
    (ι : MaskIndex→MaskIndex) (c e : ℝ) :
    Continuous (actualNormalizedMaskGroupDot s ι c e) := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  exact actualAtomGroup_continuous_dot false c e (actualDyadicScaleDot (ι i).1)
    (actualDyadicScaleDot (ι i).2)

def actualNormalizedMaskActionDot (s : Finset MaskIndex) (ι : MaskIndex→MaskIndex)
    (c e : ℝ) (p : MaskPoint s) (X : Aug) : Aug :=
  groupMul X (actualNormalizedMaskGroupDot s ι c e p).1

theorem actualNormalizedMaskAction_preserves_dot (s : Finset MaskIndex)
    (ι : MaskIndex→MaskIndex) (c e : ℝ) (p : MaskPoint s) :
    MeasurePreserving (actualNormalizedMaskActionDot s ι c e p)
      ambientMeasureDot ambientMeasureDot :=
  ambientRight_preserves_dot (actualNormalizedMaskGroupDot s ι c e p)

theorem actualNormalizedMaskAction_joint_dot (s : Finset MaskIndex)
    (ι : MaskIndex→MaskIndex) (c e : ℝ) :
    Measurable (fun z : MaskPoint s×Aug=>actualNormalizedMaskActionDot s ι c e z.1 z.2) := by
  have hG := actualNormalizedMaskGroup_continuous_dot s ι c e
  have hcont : Continuous (fun z : MaskPoint s × Aug =>
      actualNormalizedMaskActionDot s ι c e z.1 z.2) :=
    (actualGroupMul_contDiff_dot 1).continuous.comp
      (continuous_snd.prodMk (continuous_subtype_val.comp (hG.comp continuous_fst)))
  haveI : OpensMeasurableSpace (MaskPoint s × Aug) := by
    unfold MaskPoint Aug
    infer_instance
  exact hcont.measurable

theorem actualNormalizedMaskAction_strong_dot (s : Finset MaskIndex)
    (ι : MaskIndex→MaskIndex) (c e : ℝ) (v : AmbientL2Dot) :
    AEStronglyMeasurable (fun p : MaskPoint s=>rawRightActionDot ambientMeasureDot
      (actualNormalizedMaskActionDot s ι c e)
      (actualNormalizedMaskAction_preserves_dot s ι c e) p v) (maskMeasure s) := by
  exact ((ambientRightCLM_continuous_dot v).comp
    (actualNormalizedMaskGroup_continuous_dot s ι c e)).aestronglyMeasurable

section Mask
variable (s : Finset MaskIndex) (ι : MaskIndex→MaskIndex) (c e : ℝ)
variable {r A : ℝ} (ψ χ : MaskIndex→ℝ→ℂ)
  (hψ : ∀ p∈s,ScalarCancellationProfileDot r A (ψ p))
  (hχ : ∀ p∈s,ScalarCancellationProfileDot r A (χ p))

include hψ hχ

theorem actualNormalizedMaskWeight_measurable_dot :
    Measurable (arrayKernel s ψ χ) := by
  apply measurable_from_prod_countable_right
  intro i
  exact ((hψ i i.2).smooth.continuous.comp continuous_fst).measurable.mul
    ((hχ i i.2).smooth.continuous.comp continuous_snd).measurable

theorem actualNormalizedMaskWeight_integrable_dot :
    Integrable (arrayKernel s ψ χ) (maskMeasure s) := by
  letI : SigmaFinite (maskMeasure s) := by unfold maskMeasure; infer_instance
  have hM := actualNormalizedMaskWeight_measurable_dot s ψ χ hψ hχ
  apply (integrable_prod_iff hM.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (fun i=>?_ ),Integrable.of_finite⟩
  exact actualAtomWeight_integrable_dot (hψ i i.2) (hχ i i.2) false

def actualNormalizedRawKernelDot : VectorKernelDot (maskMeasure s) AmbientL2Dot := by
  letI : SigmaFinite (maskMeasure s) := by unfold maskMeasure; infer_instance
  exact rawRightKernelDot ambientMeasureDot (maskMeasure s) (arrayKernel s ψ χ)
    (actualNormalizedMaskWeight_integrable_dot s ψ χ hψ hχ)
    (actualNormalizedMaskActionDot s ι c e)
    (actualNormalizedMaskAction_preserves_dot s ι c e)
    (actualNormalizedMaskAction_strong_dot s ι c e)

/-- The counted raw kernel is exactly the sum of the actual rescaled
dyadic atoms. This is an identity of continuous linear maps, justified
through vectorwise Bochner Fubini on counting measure × Lebesgue. -/
theorem actualNormalizedRawKernel_eq_sum_dot :
    integratedKernelDot (actualNormalizedRawKernelDot s ι c e ψ χ hψ hχ) =
      ∑ i : ↥s,actualDyadicAtomDot (hψ i i.2) (hχ i i.2) c e (ι i) := by
  apply ContinuousLinearMap.ext
  intro v
  let K := actualNormalizedRawKernelDot s ι c e ψ χ hψ hχ
  change integratedKernelDot K v = _
  rw [integratedKernel_apply_dot K v]
  simp only [FunLike.coe_sum,Finset.sum_apply]
  have hI := vectorKernelIntegrable_dot K v
  change (∫ p : MaskPoint s,K.weight p • K.action p v ∂
    (Measure.count.prod (volume : Measure (ℝ×ℝ))))=_
  rw [Measure.volume_eq_prod (α:=ℝ) (β:=ℝ),integral_prod _ hI,integral_count]
  apply Finset.sum_congr rfl
  intro i _
  rw [actualDyadicAtomDot,integratedKernel_apply_dot]
  rfl

/-- Scoped raw normalized array bound for any concrete finite input
window and any output window. Input L¹ is derived from finite support
and finite L² mass by the genuine raw-shift lemma. -/
theorem actualNormalizedRawMask_window_dot {L : ℝ} (hL : 0≤L)
    (hOp : ‖∑ i : ↥s,actualDyadicAtomDot (hψ i i.2) (hχ i i.2) c e (ι i)‖≤L)
    {F : Aug→ℂ} (hFm : Measurable F) {t o : Set Aug}
    (ht : MeasurableSet t) (htfin : ambientMeasureDot t<∞)
    (hSupp : Function.support F⊆t)
    (hMass : rawL2MassDot (ambientMeasureDot.restrict t) F≠∞) :
    rawL2MassDot (ambientMeasureDot.restrict o)
      (rawRightShiftDot (maskMeasure s) (arrayKernel s ψ χ)
        (actualNormalizedMaskActionDot s ι c e) F)≤
      ENNReal.ofReal (L^2)*rawL2MassDot (ambientMeasureDot.restrict t) F := by
  letI : SigmaFinite (maskMeasure s) := by unfold maskMeasure; infer_instance
  apply rawRightShift_window_bound_dot ambientMeasureDot (maskMeasure s)
    (actualNormalizedMaskWeight_measurable_dot s ψ χ hψ hχ)
    (actualNormalizedMaskWeight_integrable_dot s ψ χ hψ hχ)
    (actualNormalizedMaskActionDot s ι c e)
    (actualNormalizedMaskAction_joint_dot s ι c e)
    (actualNormalizedMaskAction_preserves_dot s ι c e)
    (actualNormalizedMaskAction_strong_dot s ι c e) hL _ hFm ht htfin hSupp hMass
  change ‖integratedKernelDot (actualNormalizedRawKernelDot s ι c e ψ χ hψ hχ)‖≤L
  rw [actualNormalizedRawKernel_eq_sum_dot]
  exact hOp
end Mask

#print axioms actualNormalizedMaskAction_joint_dot
#print axioms actualNormalizedMaskAction_strong_dot
#print axioms actualNormalizedRawKernel_eq_sum_dot
#print axioms actualNormalizedRawMask_window_dot
end Flandrin.Graph.MatrixStreet
