module
public import WignerSupplementGeneralStreetHaarCompareDot
public import WignerSteinStreetRawL2ShiftDot
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.Compactness.SigmaCompact

@[expose] public section

/-! The actual unmodulated counted StreetMask as a finite sum of
integrated right regular operators on right Haar times the two
central Lebesgue coordinates. The central coordinates are kept
literal; modulation is restored later by the author's native
StreetMask.modulate. No operator-norm measurable Bochner integral
or point evaluation of an L² equivalence class is used. -/
noncomputable section
namespace Flandrin.Graph

open MeasureTheory MeasureTheory.Measure WignerPaperISteinStreet Wigner.SupplementPV Set Metric
open scoped ENNReal BigOperators

section Action
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (ν : Measure G) [SigmaFinite ν] [IsMulRightInvariant ν] [IsFiniteMeasureOnCompacts ν]

abbrev GeneralStreetSpaceDot (G : Type*) := G × (ℝ × ℝ)

abbrev generalStreetRightMeasureDot : Measure (GeneralStreetSpaceDot G) :=
  ν.prod (volume : Measure (ℝ×ℝ))

abbrev GeneralStreetL2Dot := RawL2Dot (generalStreetRightMeasureDot ν)

def generalStreetTranslateDot (a x : GeneralStreetSpaceDot G) : GeneralStreetSpaceDot G :=
  (x.1*a.1,x.2+a.2)

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [IsFiniteMeasureOnCompacts ν] in
theorem generalStreetTranslate_preserves_dot (a : GeneralStreetSpaceDot G) :
    MeasurePreserving (generalStreetTranslateDot a)
      (generalStreetRightMeasureDot ν) (generalStreetRightMeasureDot ν) :=
  (measurePreserving_mul_right ν a.1).prod
    ((measurePreserving_add_right (volume : Measure ℝ) a.2.1).prod
      (measurePreserving_add_right (volume : Measure ℝ) a.2.2))

def generalStreetRightActionDot (a : GeneralStreetSpaceDot G) :
    GeneralStreetL2Dot ν →L[ℂ] GeneralStreetL2Dot ν :=
  rawRightActionDot (generalStreetRightMeasureDot ν) generalStreetTranslateDot
    (generalStreetTranslate_preserves_dot ν) a

theorem generalStreetRightAction_continuous_dot (f : GeneralStreetL2Dot ν) :
    Continuous (fun a : GeneralStreetSpaceDot G => generalStreetRightActionDot ν a f) := by
  let F : C(GeneralStreetSpaceDot G × GeneralStreetSpaceDot G,GeneralStreetSpaceDot G) :=
    ⟨fun p => generalStreetTranslateDot p.1 p.2,by unfold generalStreetTranslateDot; fun_prop⟩
  let g := F.curry
  have : IsLocallyFiniteMeasure (generalStreetRightMeasureDot ν) := by
    unfold generalStreetRightMeasureDot
    infer_instance
  have : InnerRegularCompactLTTop (generalStreetRightMeasureDot ν) := by
    let : Regular (generalStreetRightMeasureDot ν) :=
      Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    infer_instance
  exact (continuous_const : Continuous (fun _ : GeneralStreetSpaceDot G => f)).compMeasurePreservingLp
    g.continuous (generalStreetTranslate_preserves_dot ν) (by norm_num)

end Action

section Atom
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (ν : Measure G) [SigmaFinite ν] [IsMulRightInvariant ν] [IsFiniteMeasureOnCompacts ν]
  (g : ℝ×ℝ → G) (hg : Continuous g) (r : ℝ)
  (ψ χ : MaskIndex → ℝ → ℂ) {A : ℝ}

def generalStreetAtomGroupDot (i : MaskIndex) (z : ℝ×ℝ) : GeneralStreetSpaceDot G :=
  (g (maskArgs r i z),maskArgs r i z)

omit [Group G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
include hg in
theorem generalStreetAtomGroup_continuous_dot (i : MaskIndex) :
    Continuous (generalStreetAtomGroupDot g r i) := by
  have h : Continuous (maskArgs r i) := by unfold maskArgs; fun_prop
  exact (hg.comp h).prodMk h

def generalStreetAtomKernelDot (i : MaskIndex)
    (hψ : LocalBump (ψ i) A) (hχ : LocalBump (χ i) A) :
    VectorKernelDot (volume.prod volume : Measure (ℝ×ℝ)) (GeneralStreetL2Dot ν) where
  weight := maskWeight ψ χ 0 0 r i
  action z := generalStreetRightActionDot ν (generalStreetAtomGroupDot g r i z)
  integrable_weight := maskWeight_integrable hψ hχ 0 0 r
  stronglyMeasurable_apply x := ((generalStreetRightAction_continuous_dot ν x).comp
    (generalStreetAtomGroup_continuous_dot g hg r i)).aestronglyMeasurable
  contractive z x := (rawRightAction_norm_dot (generalStreetRightMeasureDot ν)
    generalStreetTranslateDot (generalStreetTranslate_preserves_dot ν)
    (generalStreetAtomGroupDot g r i z) x).le

def generalStreetAtomDot (i : MaskIndex)
    (hψ : LocalBump (ψ i) A) (hχ : LocalBump (χ i) A) :
    GeneralStreetL2Dot ν →L[ℂ] GeneralStreetL2Dot ν :=
  integratedKernelDot (generalStreetAtomKernelDot ν g hg r ψ χ i hψ hχ)

theorem generalStreetAtom_action_continuous_dot (i : MaskIndex)
    (hψ : LocalBump (ψ i) A) (hχ : LocalBump (χ i) A) (x : GeneralStreetL2Dot ν) :
    Continuous (fun z => (generalStreetAtomKernelDot ν g hg r ψ χ i hψ hχ).action z x) :=
  (generalStreetRightAction_continuous_dot ν x).comp
    (generalStreetAtomGroup_continuous_dot g hg r i)

variable (s : Finset MaskIndex)
  (hψ : ∀ p∈s, LocalBump (ψ p) A) (hχ : ∀ p∈s, LocalBump (χ p) A)

def generalStreetMaskGroupDot (p : MaskPoint s) : GeneralStreetSpaceDot G :=
  generalStreetAtomGroupDot g r p.1 p.2

omit [Group G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
include hg in
theorem generalStreetMaskGroup_continuous_dot :
    Continuous (generalStreetMaskGroupDot g r s) := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  exact generalStreetAtomGroup_continuous_dot g hg r i

def generalStreetMaskActionDot (p : MaskPoint s) (x : GeneralStreetSpaceDot G) :
    GeneralStreetSpaceDot G :=
  generalStreetTranslateDot (generalStreetMaskGroupDot g r s p) x

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [IsFiniteMeasureOnCompacts ν] in
theorem generalStreetMaskAction_preserves_dot (p : MaskPoint s) :
    MeasurePreserving (generalStreetMaskActionDot g r s p)
      (generalStreetRightMeasureDot ν) (generalStreetRightMeasureDot ν) :=
  generalStreetTranslate_preserves_dot ν (generalStreetMaskGroupDot g r s p)

omit [T2Space G] [LocallyCompactSpace G] in
include hg in
theorem generalStreetMaskAction_joint_dot :
    Measurable (fun v : MaskPoint s × GeneralStreetSpaceDot G =>
      generalStreetMaskActionDot g r s v.1 v.2) := by
  have hG := generalStreetMaskGroup_continuous_dot g hg r s
  have hc : Continuous (fun v : MaskPoint s × GeneralStreetSpaceDot G =>
      generalStreetMaskActionDot g r s v.1 v.2) := by
    unfold generalStreetMaskActionDot generalStreetTranslateDot
    exact (continuous_snd.fst.mul (hG.comp continuous_fst).fst).prodMk
      (continuous_snd.snd.add (hG.comp continuous_fst).snd)
  have : OpensMeasurableSpace (MaskPoint s × GeneralStreetSpaceDot G) := by
    unfold MaskPoint GeneralStreetSpaceDot
    infer_instance
  exact hc.measurable

include hg in
theorem generalStreetMaskAction_strong_dot (v : GeneralStreetL2Dot ν) :
    AEStronglyMeasurable (fun p : MaskPoint s =>
      rawRightActionDot (generalStreetRightMeasureDot ν) (generalStreetMaskActionDot g r s)
        (generalStreetMaskAction_preserves_dot ν g r s) p v) (maskMeasure s) :=
  ((generalStreetRightAction_continuous_dot ν v).comp
    (generalStreetMaskGroup_continuous_dot g hg r s)).aestronglyMeasurable

include hψ hχ in
theorem generalStreetMaskWeight_measurable_dot :
    Measurable (maskKernel s ψ χ 0 0 r) := by
  apply measurable_from_prod_countable_right
  intro i
  exact (maskWeight_cont (hψ i i.2) (hχ i i.2) 0 0 r).measurable

def generalStreetRawMaskKernelDot :
    VectorKernelDot (maskMeasure s) (GeneralStreetL2Dot ν) := by
  let : SigmaFinite (maskMeasure s) := by unfold maskMeasure; infer_instance
  exact rawRightKernelDot (generalStreetRightMeasureDot ν) (maskMeasure s)
    (maskKernel s ψ χ 0 0 r) (maskKernel_integrable hψ hχ 0 0 r)
    (generalStreetMaskActionDot g r s) (generalStreetMaskAction_preserves_dot ν g r s)
    (generalStreetMaskAction_strong_dot ν g hg r s)

theorem generalStreetRawMask_eq_sum_dot :
    integratedKernelDot (generalStreetRawMaskKernelDot ν g hg r ψ χ s hψ hχ) =
      ∑ i : ↥s, generalStreetAtomDot ν g hg r ψ χ i (hψ i i.2) (hχ i i.2) := by
  apply ContinuousLinearMap.ext
  intro v
  let K := generalStreetRawMaskKernelDot ν g hg r ψ χ s hψ hχ
  change integratedKernelDot K v = _
  rw [integratedKernel_apply_dot K v]
  simp only [FunLike.coe_sum,Finset.sum_apply]
  have hI := vectorKernelIntegrable_dot K v
  change (∫ p : MaskPoint s, K.weight p • K.action p v ∂
    (Measure.count.prod (volume.prod volume))) = _
  rw [integral_prod _ hI,integral_count]
  apply Finset.sum_congr rfl
  intro i _
  rw [generalStreetAtomDot,integratedKernel_apply_dot]
  rfl

/-- Unmodulated StreetMask on actual right Haar windows, obtained
from the literal finite atom operator bound by counted Fubini and
the native raw L² a.e. identification. -/
theorem generalStreetMask_of_atom_sum_dot (S T : Set G) (hT : IsCompact T)
    (R L : ℝ) (hL : 0 ≤ L)
    (hOp : ‖∑ i : ↥s, generalStreetAtomDot ν g hg r ψ χ i (hψ i i.2) (hχ i i.2)‖ ≤ L) :
    StreetMask ν S T g s ψ χ r R L := by
  unfold StreetMask StreetEstimate
  intro F hFm hSupp hMass
  let D := closedBall (0:ℝ×ℝ) (2*R)
  let B := closedBall (0:ℝ×ℝ) R
  have ht : MeasurableSet (T ×ˢ D) := hT.isClosed.measurableSet.prod measurableSet_closedBall
  have htfin : generalStreetRightMeasureDot ν (T ×ˢ D) < ∞ :=
    (hT.prod (isCompact_closedBall _ _)).measure_lt_top
  have hin : rawL2MassDot ((generalStreetRightMeasureDot ν).restrict (T ×ˢ D)) F ≠ ∞ := by
    unfold generalStreetRightMeasureDot
    rw [← Measure.prod_restrict]
    exact hMass
  let : SigmaFinite (maskMeasure s) := by unfold maskMeasure; infer_instance
  have h := rawRightShift_window_bound_dot (generalStreetRightMeasureDot ν) (maskMeasure s)
    (generalStreetMaskWeight_measurable_dot r ψ χ s hψ hχ)
    (maskKernel_integrable hψ hχ 0 0 r)
    (generalStreetMaskActionDot g r s) (generalStreetMaskAction_joint_dot g hg r s)
    (generalStreetMaskAction_preserves_dot ν g r s)
    (generalStreetMaskAction_strong_dot ν g hg r s) hL
    (show ‖integratedKernelDot (generalStreetRawMaskKernelDot ν g hg r ψ χ s hψ hχ)‖ ≤ L
      from by rw [generalStreetRawMask_eq_sum_dot]; exact hOp)
    (s:=T ×ˢ D) (o:=S ×ˢ B) hFm ht htfin hSupp hin
  simp only [generalStreetRightMeasureDot,← Measure.prod_restrict] at h
  exact h

end Atom

#print axioms generalStreetTranslate_preserves_dot
#print axioms generalStreetRightAction_continuous_dot
#print axioms generalStreetAtomGroup_continuous_dot
#print axioms generalStreetAtom_action_continuous_dot
#print axioms generalStreetMaskGroup_continuous_dot
#print axioms generalStreetMaskAction_preserves_dot
#print axioms generalStreetMaskAction_joint_dot
#print axioms generalStreetMaskAction_strong_dot
#print axioms generalStreetMaskWeight_measurable_dot
#print axioms generalStreetRawMask_eq_sum_dot
#print axioms generalStreetMask_of_atom_sum_dot
end Flandrin.Graph
