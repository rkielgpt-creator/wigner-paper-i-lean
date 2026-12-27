module
public import WignerSupplementOneParameterActualUniformModulatedUnitaryDot
public import WignerSteinStreetRawL2ShiftDot
public import WignerSupplementGeneralStreetHaarCompareDot
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.Compactness.SigmaCompact

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set MeasureTheory MeasureTheory.Measure Flandrin.Graph Wigner.SupplementPV WignerPaperISteinStreet
open scoped ENNReal BigOperators

section Right
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (ν : Measure G) [SigmaFinite ν] [IsMulRightInvariant ν] [IsFiniteMeasureOnCompacts ν]

/-- Actual right translation on the original group. No evaluation
of an L² equivalence class is used to define its unitary action. -/
def oneParamRawRightTranslateDot (a x : G) : G := x*a

theorem oneParamRawRightTranslate_preserves_dot
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [SigmaFinite ν] [IsMulRightInvariant ν] [IsFiniteMeasureOnCompacts ν]
    (a : G) :
    MeasurePreserving (oneParamRawRightTranslateDot a) ν ν :=
  measurePreserving_mul_right ν a

def oneParamRawRightActionDot (a : G) : RawL2Dot ν→L[ℂ]RawL2Dot ν :=
  rawRightActionDot ν oneParamRawRightTranslateDot (oneParamRawRightTranslate_preserves_dot ν) a

theorem oneParamRawRightAction_apply_dot (a : G) (x : RawL2Dot ν) :
    oneParamRawRightActionDot ν a x=
      Lp.compMeasurePreserving (oneParamRawRightTranslateDot a)
        (oneParamRawRightTranslate_preserves_dot ν a) x :=
  rfl

theorem oneParamRawRightAction_continuous_dot (x : RawL2Dot ν) :
    Continuous (fun a : G=>oneParamRawRightActionDot ν a x) := by
  let F : C(G×G,G) := ⟨fun p=>oneParamRawRightTranslateDot p.1 p.2,continuous_snd.mul continuous_fst⟩
  let f := F.curry
  let : IsLocallyFiniteMeasure ν := inferInstance
  have : InnerRegularCompactLTTop ν := by
    let : Regular ν := Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    infer_instance
  exact (continuous_const : Continuous (fun _ : G=>x)).compMeasurePreservingLp
    f.continuous (oneParamRawRightTranslate_preserves_dot ν) (by norm_num)

/-- The actual right-Haar regular representation as the exact
strong unitary action consumed by the modulated operator
theorem. Its group law uses actual right translations, and its
isometry is the measure-preserving L² action. -/
def oneParamRawRightUnitaryDot : OneParamStrongUnitaryActionDot G (RawL2Dot ν) where
  act := oneParamRawRightActionDot ν
  one x := by
    have he : oneParamRawRightTranslateDot (1:G)=id := by
      funext z
      simp [oneParamRawRightTranslateDot]
    simpa only [oneParamRawRightAction_apply_dot,he] using Lp.compMeasurePreserving_id_apply x
  mul a b x := by
    have he : oneParamRawRightTranslateDot (a*b)=
        oneParamRawRightTranslateDot b ∘ oneParamRawRightTranslateDot a := by
      funext z
      simp only [oneParamRawRightTranslateDot,Function.comp_def,mul_assoc]
    simpa only [oneParamRawRightAction_apply_dot,he] using Lp.compMeasurePreserving_comp_apply x
      (oneParamRawRightTranslate_preserves_dot ν b) (oneParamRawRightTranslate_preserves_dot ν a)
  norm_map a x := rawRightAction_norm_dot ν oneParamRawRightTranslateDot
    (oneParamRawRightTranslate_preserves_dot ν) a x
  strong := oneParamRawRightAction_continuous_dot ν

/-- Convert the proved true integrated regular-representation
operator norm to the author's literal measurable scalar local
translation bound, by the existing native raw L² a.e.
identification. The original group and physical profile are
used on the original input/output windows. -/
theorem oneParamRawRightScalar_window_bound_dot
    (g : ℝ→G) (hg : Continuous g) (k : ℝ→ℂ) (hkm : Measurable k) (hk : Integrable k volume)
    (S T : Set G) (hT : IsCompact T) {B : ℝ} (hB : 0≤B)
    (hOp : ‖oneParamUnitaryAtomDot (oneParamRawRightUnitaryDot ν) g hg 1 k hk‖≤B)
    (f : G→ℂ) (hf : Measurable f) (hSupp : Function.support f⊆T)
    (hMass : localL2MassDot (ν.restrict T) f≠∞) :
    localL2MassDot (ν.restrict S) (localScalarTranslationDot volume g k f)≤
      ENNReal.ofReal (B^2)*localL2MassDot (ν.restrict T) f := by
  let T' := fun t : ℝ=>oneParamRawRightTranslateDot (g t)
  have hPres (t : ℝ) : MeasurePreserving (T' t) ν ν :=
    oneParamRawRightTranslate_preserves_dot ν (g t)
  have hJoint : Measurable (fun z : ℝ×G=>T' z.1 z.2) :=
    (continuous_snd.mul (hg.comp continuous_fst)).measurable
  have hAct (t : ℝ) : rawRightActionDot ν T' hPres t=
      (oneParamRawRightUnitaryDot ν).act (g t) :=
    rfl
  have hStrong (x : RawL2Dot ν) : AEStronglyMeasurable
      (fun t=>rawRightActionDot ν T' hPres t x) volume := by
    simp only [hAct]
    exact (((oneParamRawRightUnitaryDot ν).strong x).comp hg).aestronglyMeasurable
  have hEq : integratedKernelDot (rawRightKernelDot ν volume k hk T' hPres hStrong)=
      oneParamUnitaryAtomDot (oneParamRawRightUnitaryDot ν) g hg 1 k hk := by
    apply ContinuousLinearMap.ext
    intro x
    rw [integratedKernel_apply_dot,oneParamUnitaryAtom_apply_dot]
    apply integral_congr_ae
    filter_upwards with t
    change k t • rawRightActionDot ν T' hPres t x=
      k t • (oneParamRawRightUnitaryDot ν).act (g (1*t)) x
    rw [one_mul,hAct]
  have h := rawRightShift_window_bound_dot ν volume hkm hk T' hJoint hPres hStrong hB
    (show ‖integratedKernelDot (rawRightKernelDot ν volume k hk T' hPres hStrong)‖≤B by rw [hEq]; exact hOp)
    (s:=T) (o:=S) hf hT.isClosed.measurableSet hT.measure_lt_top hSupp hMass
  exact h

end Right

section Comparison
variable {G : Type*} [MeasurableSpace G] [Mul G]
  {μ ν : Measure G} {S T : Set G}
  {g : ℝ→G} {k : ℝ→ℂ} {B : ℝ}

/-- Scalar local output/input mass comparison. Consume the
finite local both-Haar comparison on compact windows, retaining
the exact physical translating map, mask and phase. -/
theorem oneParamLocalScalarBound_compare_measures_dot
    {c d : ℝ≥0∞} (hc : c≠∞) (hd : d≠∞)
    (hOut : μ.restrict S≤c • ν.restrict S) (hIn : ν.restrict T≤d • μ.restrict T)
    (h : ∀ f : G→ℂ,Measurable f→Function.support f⊆T→localL2MassDot (ν.restrict T) f≠∞→
      localL2MassDot (ν.restrict S) (localScalarTranslationDot volume g k f)≤
        ENNReal.ofReal (B^2)*localL2MassDot (ν.restrict T) f)
    (f : G→ℂ) (hf : Measurable f) (hSupp : Function.support f⊆T)
    (hMass : localL2MassDot (μ.restrict T) f≠∞) :
    localL2MassDot (μ.restrict S) (localScalarTranslationDot volume g k f)≤
      ENNReal.ofReal ((Real.sqrt ((c*d).toReal*B^2))^2)*localL2MassDot (μ.restrict T) f := by
  have hInput : localL2MassDot (ν.restrict T) f≤d*localL2MassDot (μ.restrict T) f := by
    change (∫⁻ x,ENNReal.ofReal (‖f x‖^2) ∂ν.restrict T)≤_
    simpa only [localL2MassDot,lintegral_smul_measure,smul_eq_mul] using (lintegral_mono' hIn le_rfl :
      (∫⁻ x,ENNReal.ofReal (‖f x‖^2) ∂ν.restrict T)≤
        ∫⁻ x,ENNReal.ofReal (‖f x‖^2) ∂(d • μ.restrict T))
  have hMass' : localL2MassDot (ν.restrict T) f≠∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hd hMass) hInput
  let W := localScalarTranslationDot volume g k f
  have hOutput : localL2MassDot (μ.restrict S) W≤c*localL2MassDot (ν.restrict S) W := by
    change (∫⁻ x,ENNReal.ofReal (‖W x‖^2) ∂μ.restrict S)≤_
    simpa only [localL2MassDot,lintegral_smul_measure,smul_eq_mul] using (lintegral_mono' hOut le_rfl :
      (∫⁻ x,ENNReal.ofReal (‖W x‖^2) ∂μ.restrict S)≤
        ∫⁻ x,ENNReal.ofReal (‖W x‖^2) ∂(c • ν.restrict S))
  change localL2MassDot (μ.restrict S) W≤_
  calc
    _≤c*localL2MassDot (ν.restrict S) W := hOutput
    _≤c*(ENNReal.ofReal (B^2)*localL2MassDot (ν.restrict T) f) :=
      mul_le_mul_right (h f hf hSupp hMass') c
    _≤c*(ENNReal.ofReal (B^2)*(d*localL2MassDot (μ.restrict T) f)) :=
      mul_le_mul_right (mul_le_mul_right hInput _) _
    _=_ := by
      rw [Real.sq_sqrt (by positivity),ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (ENNReal.mul_ne_top hc hd)]
      ac_rfl

end Comparison

#check oneParamRawRightTranslateDot
#print axioms oneParamRawRightTranslateDot
#check oneParamRawRightTranslate_preserves_dot
#print axioms oneParamRawRightTranslate_preserves_dot
#check oneParamRawRightActionDot
#print axioms oneParamRawRightActionDot
#check oneParamRawRightAction_apply_dot
#print axioms oneParamRawRightAction_apply_dot
#check oneParamRawRightAction_continuous_dot
#print axioms oneParamRawRightAction_continuous_dot
#check oneParamRawRightUnitaryDot
#print axioms oneParamRawRightUnitaryDot
#check oneParamRawRightScalar_window_bound_dot
#print axioms oneParamRawRightScalar_window_bound_dot
#check oneParamLocalScalarBound_compare_measures_dot
#print axioms oneParamLocalScalarBound_compare_measures_dot

end Wigner.Supplement51.Parametric
