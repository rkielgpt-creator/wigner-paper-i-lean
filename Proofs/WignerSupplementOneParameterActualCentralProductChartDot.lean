module
public import WignerSupplementGeneralAnalyticGroupInterfaceDot
public import SupplementGraphStreetCharacter
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Analysis.Analytic.Linear

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Set Filter MeasureTheory Flandrin.Graph Wigner.SupplementPV
open scoped Topology ENNReal

/-- The literal additive central clock, written as a multiplicative
group only so that the established actual group-chart interface
applies without changing its law. Its chart is a genuine global
homeomorphism with source and target the entire real line. -/
def oneParamCentralClockChartDot : OpenPartialHomeomorph (Multiplicative ℝ) ℝ :=
  ((Homeomorph.ofAdd : ℝ ≃ₜ Multiplicative ℝ).symm).toOpenPartialHomeomorph

theorem oneParamCentralClockChart_apply_dot (t : Multiplicative ℝ) :
    oneParamCentralClockChartDot t=t.toAdd := rfl

theorem oneParamCentralClockChart_symm_apply_dot (t : ℝ) :
    oneParamCentralClockChartDot.symm t=Multiplicative.ofAdd t := rfl

theorem oneParamCentralClockChart_source_dot :
    oneParamCentralClockChartDot.source=univ := rfl

theorem oneParamCentralClockChart_target_dot :
    oneParamCentralClockChartDot.target=univ := rfl

section Actual
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

/-- Actual central product group chart. The group is the genuine
product, not a matrix or faithful ambient embedding. The two
chart laws are the actual original multiplication/inverse and
ordinary addition/negation of the real clock. -/
def oneParamCentralProductChartDot :
    PaperLocalAnalyticGroupChartDot (G×Multiplicative ℝ) (E×ℝ) where
  chart := C.chart.prod oneParamCentralClockChartDot
  one_mem := by
    change (1:G)∈C.chart.source ∧ (1:Multiplicative ℝ)∈oneParamCentralClockChartDot.source
    rw [oneParamCentralClockChart_source_dot]
    exact ⟨C.one_mem,mem_univ _⟩
  chart_one := by
    change (C.chart 1,(1:Multiplicative ℝ).toAdd)=(0:E×ℝ)
    exact Prod.ext C.chart_one rfl
  mul_analytic := by
    let Z := (E×ℝ)×(E×ℝ)
    let P₁ : Z→L[ℝ](E×ℝ) := ContinuousLinearMap.fst ℝ _ _
    let P₂ : Z→L[ℝ](E×ℝ) := ContinuousLinearMap.snd ℝ _ _
    let P : Z→L[ℝ](E×E) := ((ContinuousLinearMap.fst ℝ E ℝ).comp P₁).prod
      ((ContinuousLinearMap.fst ℝ E ℝ).comp P₂)
    let T₁ : Z→L[ℝ]ℝ := (ContinuousLinearMap.snd ℝ E ℝ).comp P₁
    let T₂ : Z→L[ℝ]ℝ := (ContinuousLinearMap.snd ℝ E ℝ).comp P₂
    have hP : AnalyticAt ℝ (fun z : E×E=>C.chart (C.chart.symm z.1*C.chart.symm z.2)) (P 0) := by
      rw [map_zero]
      exact C.mul_analytic
    have hM : AnalyticAt ℝ (fun z : Z=>C.chart (C.chart.symm z.1.1*C.chart.symm z.2.1)) 0 :=
      hP.comp (P.analyticAt 0)
    have hT : AnalyticAt ℝ (fun z : Z=>z.1.2+z.2.2) 0 := (T₁+T₂).analyticAt 0
    change AnalyticAt ℝ (fun z : Z=>(C.chart (C.chart.symm z.1.1*C.chart.symm z.2.1),z.1.2+z.2.2)) 0
    exact hM.prod hT
  inv_analytic := by
    let P : (E×ℝ)→L[ℝ]E := ContinuousLinearMap.fst ℝ E ℝ
    let T : (E×ℝ)→L[ℝ]ℝ := ContinuousLinearMap.snd ℝ E ℝ
    have hP : AnalyticAt ℝ (fun z : E=>C.chart ((C.chart.symm z)⁻¹)) (P 0) := by
      rw [map_zero]
      exact C.inv_analytic
    have hI : AnalyticAt ℝ (fun z : E×ℝ=>C.chart ((C.chart.symm z.1)⁻¹)) 0 :=
      hP.comp (P.analyticAt 0)
    have hT : AnalyticAt ℝ (fun z : E×ℝ=>-z.2) 0 := (-T).analyticAt 0
    change AnalyticAt ℝ (fun z : E×ℝ=>(C.chart ((C.chart.symm z.1)⁻¹),-z.2)) 0
    exact hI.prod hT

theorem oneParamCentralProductChart_apply_dot (z : G×Multiplicative ℝ) :
    (oneParamCentralProductChartDot C).chart z=(C.chart z.1,z.2.toAdd) := rfl

theorem oneParamCentralProductChart_symm_apply_dot (z : E×ℝ) :
    (oneParamCentralProductChartDot C).chart.symm z=(C.chart.symm z.1,Multiplicative.ofAdd z.2) := rfl

theorem oneParamCentralProductChart_source_dot (z : G×Multiplicative ℝ) :
    z∈(oneParamCentralProductChartDot C).chart.source ↔ z.1∈C.chart.source := by
  change (z.1∈C.chart.source ∧ z.2∈oneParamCentralClockChartDot.source) ↔ _
  rw [oneParamCentralClockChart_source_dot]
  simp only [mem_univ,and_true]

theorem oneParamCentralProductChart_target_dot (z : E×ℝ) :
    z∈(oneParamCentralProductChartDot C).chart.target ↔ z.1∈C.chart.target := by
  change (z.1∈C.chart.target ∧ z.2∈oneParamCentralClockChartDot.target) ↔ _
  rw [oneParamCentralClockChart_target_dot]
  simp only [mem_univ,and_true]

/-- The actual original curve with the actual signed real clock.
There is no dependence on a character frequency in this group
curve or its local analytic chart. -/
def oneParamCentralLineDot {X : Type*} (g : X→ℝ→G) (u : X) (t : ℝ) :
    G×Multiplicative ℝ := (g u t,Multiplicative.ofAdd t)

theorem oneParamCentralLine_family_dot {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (K : Set X) (g : X→ℝ→G) (hg : PaperAnalyticGroupFamilyDot C K g) :
    PaperAnalyticGroupFamilyDot (oneParamCentralProductChartDot C) K (oneParamCentralLineDot g) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro u hu
    change (g u 0,Multiplicative.ofAdd (0:ℝ))=(1:G×Multiplicative ℝ)
    exact Prod.ext (hg.identity u hu) rfl
  · intro u hu
    exact (hg.continuous u hu).prodMk continuous_ofAdd
  · intro u hu
    change AnalyticAt ℝ (fun p : X×ℝ=>(C.chart (g p.1 p.2),p.2)) (u,0)
    exact (hg.analytic u hu).prod ((ContinuousLinearMap.snd ℝ X ℝ).analyticAt (u,0))
  · intro u hu
    exact (hg.chartLocal u hu).mono (fun z hz=>
      (oneParamCentralProductChart_source_dot C (oneParamCentralLineDot g z.1 z.2)).mpr hz)

end Actual

section Literal
variable {G : Type*} [Group G]

/-- Ordinary right translation by the actual lifted group element
is exactly the existing author's additive-center street shift;
multiplicative tagging does not alter the center's sign or add
a Jacobian. -/
theorem oneParamCentralLine_right_mul_dot (g : ℝ→G) (z : G×ℝ) (t : ℝ) :
    let z' : G×Multiplicative ℝ := (z.1,Multiplicative.ofAdd z.2)
    let w := z' * (g t,Multiplicative.ofAdd t)
    (w.1,w.2.toAdd)=(z.1*g t,z.2+t) := rfl

theorem oneParamCentralLine_streetShift_dot (g : ℝ→G) (k : ℝ→ℂ)
    (f : G×ℝ→ℂ) (z : G×ℝ) :
    localScalarTranslationDot volume (fun t : ℝ=>(g t,Multiplicative.ofAdd t))
      k (fun w : G×Multiplicative ℝ=>f (w.1,w.2.toAdd)) (z.1,Multiplicative.ofAdd z.2)=
    streetShift volume g (fun t : ℝ=>t) k f z := rfl

end Literal

/-- Exact character law for the author's phase exp(i a t).
No frequency bound is used. -/
theorem oneParamCentralLine_character_add_dot (a x y : ℝ) :
    shiftCharacterDot a (x+y)=shiftCharacterDot a x*shiftCharacterDot a y := by
  unfold shiftCharacterDot
  rw [←Complex.exp_add]
  congr 1; push_cast; ring

/-- The original modulated profile is exactly the unmodulated
profile times the character of the literal central coordinate. -/
theorem oneParamCentralLine_profile_character_dot (r : ℝ) (s : Finset ℕ)
    (ψ : ℕ→ℝ→ℂ) (a : ℝ) (A : ℝ→ℂ) (t : ℝ) :
    generalLineProfileDot r s ψ 0 A t*shiftCharacterDot a t=
      generalLineProfileDot r s ψ a A t := by
  simp only [generalLineProfileDot,shiftCharacterDot,zero_mul,Complex.ofReal_zero,
    Complex.exp_zero,mul_one]

section Receiver
variable {G : Type*} [MeasurableSpace G] [Mul G]
  (μ : Measure G) [SFinite μ] (S T : Set G)

/-- The actual one-axis unit-amplitude character receiver, with
fixed central windows of radii one and three. Consume the existing
native StreetEstimate.character, retaining its precise coordinate
cost and the author's original arbitrary finite dyadic profile.
Only the unmodulated central StreetEstimate is a premise; there
is no bound on the modulation frequency. This is not a proof
of that unmodulated scalar estimate. -/
theorem oneParamCentralLine_street_character_dot (g : ℝ→G) (r : ℝ) (hr : 0<r) (hr₁ : r≤1)
    (s : Finset ℕ) (ψ : ℕ→ℝ→ℂ) {J : ℕ→ℝ}
    (hψ : ∀ i∈s,PaperDyadicBumpDot J (ψ i)) (L : ℝ)
    (hStreet : StreetEstimate μ (volume:Measure ℝ) S T (Icc (-1:ℝ) 1) (Icc (-3:ℝ) 3)
      volume g (fun t : ℝ=>t) (generalLineProfileDot r s ψ 0 (fun _=>1)) L)
    (a : ℝ) (f : G→ℂ) (hf : Measurable f) (hs : Function.support f⊆T)
    (hi : localL2MassDot (μ.restrict T) f≠∞) :
    localL2MassDot (μ.restrict S) (localScalarTranslationDot volume g
      (generalLineProfileDot r s ψ a (fun _=>1)) f)≤
      ENNReal.ofReal ((coordinateCost L ((volume:Measure ℝ) (Icc (-1:ℝ) 1))
        ((volume:Measure ℝ) (Icc (-3:ℝ) 3)))^2)*localL2MassDot (μ.restrict T) f := by
  have hB₀ : (volume:Measure ℝ) (Icc (-1:ℝ) 1)≠0 := by
    rw [Real.volume_Icc]
    norm_num
  have hBfin : (volume:Measure ℝ) (Icc (-1:ℝ) 1)≠∞ := measure_Icc_lt_top.ne
  have hDfin : (volume:Measure ℝ) (Icc (-3:ℝ) 3)≠∞ := measure_Icc_lt_top.ne
  have hχ : Continuous (shiftCharacterDot a) :=
    continuous_iff_continuousAt.mpr (fun t=>(char_hasDeriv a t).continuousAt)
  have hTrans (z : ℝ) (hz : z∈Icc (-1:ℝ) 1) (t : ℝ)
      (ht : generalLineProfileDot r s ψ 0 (fun _=>1) t≠0) :
      z+t∈Icc (-3:ℝ) 3 := by
    have ht' := abs_le.mp (generalLineProfile_support_dot r hr s ψ hψ 0 (fun _=>1) ht)
    exact ⟨by linarith [hz.1,ht'.1],by linarith [hz.2,ht'.2]⟩
  have h := StreetEstimate.character hStreet measurableSet_Icc measurableSet_Icc hB₀ hBfin hDfin
    (shiftCharacterDot a) hχ.measurable (oneParamCentralLine_character_add_dot a)
    (shiftCharacter_norm_dot a) hTrans f hf hs hi
  have heq : (fun t : ℝ=>generalLineProfileDot r s ψ 0 (fun _=>1) t*shiftCharacterDot a t)=
      generalLineProfileDot r s ψ a (fun _=>1) :=
    funext (oneParamCentralLine_profile_character_dot r s ψ a (fun _=>1))
  rw [heq] at h
  exact h

end Receiver

#check oneParamCentralClockChartDot
#print axioms oneParamCentralClockChartDot
#check oneParamCentralClockChart_apply_dot
#print axioms oneParamCentralClockChart_apply_dot
#check oneParamCentralClockChart_symm_apply_dot
#print axioms oneParamCentralClockChart_symm_apply_dot
#check oneParamCentralClockChart_source_dot
#print axioms oneParamCentralClockChart_source_dot
#check oneParamCentralClockChart_target_dot
#print axioms oneParamCentralClockChart_target_dot
#check oneParamCentralProductChartDot
#print axioms oneParamCentralProductChartDot
#check oneParamCentralProductChart_apply_dot
#print axioms oneParamCentralProductChart_apply_dot
#check oneParamCentralProductChart_symm_apply_dot
#print axioms oneParamCentralProductChart_symm_apply_dot
#check oneParamCentralProductChart_source_dot
#print axioms oneParamCentralProductChart_source_dot
#check oneParamCentralProductChart_target_dot
#print axioms oneParamCentralProductChart_target_dot
#check oneParamCentralLineDot
#print axioms oneParamCentralLineDot
#check oneParamCentralLine_family_dot
#print axioms oneParamCentralLine_family_dot
#check oneParamCentralLine_right_mul_dot
#print axioms oneParamCentralLine_right_mul_dot
#check oneParamCentralLine_streetShift_dot
#print axioms oneParamCentralLine_streetShift_dot
#check oneParamCentralLine_character_add_dot
#print axioms oneParamCentralLine_character_add_dot
#check oneParamCentralLine_profile_character_dot
#print axioms oneParamCentralLine_profile_character_dot
#check oneParamCentralLine_street_character_dot
#print axioms oneParamCentralLine_street_character_dot

end Wigner.Supplement51.Parametric
