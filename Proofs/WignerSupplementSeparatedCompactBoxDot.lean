module
public import WignerSupplementSeparatedDyadicMaskDot
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section
/-! Literal compact dyadic rectangle specialization of separated-box
integration. All majorants and measurability are discharged from
the local scalar coefficient's actual continuity and partial
derivative bounds on the square; no global continuation or
operator-norm differentiation is used. -/
open MeasureTheory Set
open scoped BigOperators Topology
noncomputable section
namespace Wigner.SupplementPV

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]

def separatedBumpIntervalDot : Set ℝ:=Icc (-2) 2
def separatedBumpMeasureDot : Measure ℝ:=volume.restrict separatedBumpIntervalDot

def separatedLocalSquareDot (R:ℝ) : Set (ℝ×ℝ):=Icc (-R) R ×ˢ Icc (-R) R

theorem separatedBumpInterval_compact_dot : IsCompact separatedBumpIntervalDot:=isCompact_Icc
theorem separatedBumpInterval_measurable_dot : MeasurableSet separatedBumpIntervalDot:=isClosed_Icc.measurableSet

theorem separatedBump_abs_dot {u:ℝ} (hu:u∈separatedBumpIntervalDot) :
    |u|≤2 := abs_le.mpr hu

theorem separatedScaled_abs_le_dot {R t u:ℝ} (ht:0≤t) (hR:2*t≤R)
    (hu:u∈separatedBumpIntervalDot) : |t*u|≤R := by
  rw [abs_mul,abs_of_nonneg ht]
  calc
    _ ≤ t*2 := mul_le_mul_of_nonneg_left (separatedBump_abs_dot hu) ht
    _ = 2*t := by ring
    _ ≤ _ := hR

theorem separatedBump_integrable_dot (a:ℝ→ℂ) (ha:ContinuousOn a separatedBumpIntervalDot) :
    Integrable a separatedBumpMeasureDot :=
  ha.integrableOn_compact separatedBumpInterval_compact_dot

theorem separatedBumpMoment_integrable_dot (a:ℝ→ℂ) (ha:ContinuousOn a separatedBumpIntervalDot) :
    Integrable (fun u=>|u| * ‖a u‖) separatedBumpMeasureDot :=
  (continuous_abs.continuousOn.mul ha.norm).integrableOn_compact separatedBumpInterval_compact_dot

theorem separatedBumpScalar_full_integral_dot (a:ℝ→ℂ)
    (hs:∀ u,u∉separatedBumpIntervalDot→a u=0) :
    axisScalarFactorDot separatedBumpMeasureDot a=‖∫ u,a u‖ := by
  unfold axisScalarFactorDot separatedBumpMeasureDot
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hs]

theorem separatedBumpMoment_full_integral_dot (a:ℝ→ℂ)
    (hs:∀ u,u∉separatedBumpIntervalDot→a u=0) :
    axisMomentDot separatedBumpMeasureDot a=∫ u,|u| * ‖a u‖ := by
  unfold axisMomentDot separatedBumpMeasureDot
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  simp [hs u hu]

def separatedScaledBoxDot (F:ℝ→ℝ→E) (a b:ℝ→ℂ) (δ η:ℝ) : E :=
  separatedWeightedBoxDot separatedBumpMeasureDot separatedBumpMeasureDot a b
    (fun p=>F (δ*p.1) (η*p.2))

theorem separatedScaledBox_full_integral_dot (F:ℝ→ℝ→E) (a b:ℝ→ℂ) (δ η:ℝ)
    (ha:∀ u,u∉separatedBumpIntervalDot→a u=0)
    (hb:∀ v,v∉separatedBumpIntervalDot→b v=0) :
    separatedScaledBoxDot F a b δ η=∫ p:ℝ×ℝ,(a p.1*b p.2) • F (δ*p.1) (η*p.2) := by
  unfold separatedScaledBoxDot separatedWeightedBoxDot separatedBumpMeasureDot
  rw [Measure.prod_restrict]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro p hp
  by_cases h₁:p.1∈separatedBumpIntervalDot
  · have h₂:p.2∉separatedBumpIntervalDot := fun hh=>hp ⟨h₁,hh⟩
    simp [hb p.2 h₂]
  · simp [ha p.1 h₁]

/-- Actual one-box bound from genuine local first and mixed partials.
Both scales fit the small square because |rescaled coordinate|≤2.
The proof constructs each integrand's measurability from compact
local continuity and each axis/mixed gain via signed FTC. -/
theorem separatedScaledBox_bound_dot (F Dx Dy Dxy:ℝ→ℝ→E) (a b:ℝ→ℂ) {R D δ η:ℝ}
    (hδ:0≤δ) (hη:0≤η) (hsδ:2*δ≤R) (hsη:2*η≤R)
    (hzero:F 0 0=0)
    (ha:ContinuousOn a separatedBumpIntervalDot) (hb:ContinuousOn b separatedBumpIntervalDot)
    (hFc:ContinuousOn (fun p:ℝ×ℝ=>F p.1 p.2) (separatedLocalSquareDot R))
    (hDx:∀ x y,|x|≤R→|y|≤R→HasDerivAt (fun u=>F u y) (Dx x y) x)
    (hDy:∀ x y,|x|≤R→|y|≤R→HasDerivAt (fun v=>F x v) (Dy x y) y)
    (hDxy:∀ x y,|x|≤R→|y|≤R→HasDerivAt (fun v=>Dx x v) (Dxy x y) y)
    (hcDx:∀ y,|y|≤R→ContinuousOn (fun x=>Dx x y) (Icc (-R) R))
    (hcDy:∀ x,|x|≤R→ContinuousOn (fun y=>Dy x y) (Icc (-R) R))
    (hcDxy:∀ x,|x|≤R→ContinuousOn (fun y=>Dxy x y) (Icc (-R) R))
    (hbx:∀ x y,|x|≤R→|y|≤R→‖Dx x y‖≤D)
    (hby:∀ x y,|x|≤R→|y|≤R→‖Dy x y‖≤D)
    (hbxy:∀ x y,|x|≤R→|y|≤R→‖Dxy x y‖≤D) :
    ‖separatedScaledBoxDot F a b δ η‖≤
      D*δ*η*axisMomentDot separatedBumpMeasureDot a*axisMomentDot separatedBumpMeasureDot b+
      D*δ*axisMomentDot separatedBumpMeasureDot a*axisScalarFactorDot separatedBumpMeasureDot b+
      D*η*axisMomentDot separatedBumpMeasureDot b*axisScalarFactorDot separatedBumpMeasureDot a := by
  let I:=separatedBumpIntervalDot
  let μ:=separatedBumpMeasureDot
  let f:ℝ×ℝ→E:=fun p=>F (δ*p.1) (η*p.2)
  let M:ℝ×ℝ→E:=fun p=>separatedMixedDot F (δ*p.1) (η*p.2)
  let X:ℝ→E:=fun u=>separatedXAxisDot F (δ*u)
  let Y:ℝ→E:=fun v=>separatedYAxisDot F (η*v)
  have hR:0≤R:=(by positivity :0≤2*δ).trans hsδ
  have hz:|(0:ℝ)|≤R:=by simpa using hR
  have hdecomp (p:ℝ×ℝ) : f p=M p+X p.1+Y p.2 := by
    simpa only [f,M,X,Y,hzero,add_zero] using separated_axis_decompose_dot F (δ*p.1) (η*p.2)
  have hcontf : ContinuousOn f (I×ˢI) :=
    hFc.comp (f:=fun p : ℝ × ℝ => (δ*p.1,η*p.2)) (s:=I×ˢI) (by fun_prop) (fun p hp=>⟨
      abs_le.mp (separatedScaled_abs_le_dot hδ hsδ hp.1),
      abs_le.mp (separatedScaled_abs_le_dot hη hsη hp.2)⟩)
  have hcontX : ContinuousOn X I := by
    change ContinuousOn (fun u=>F (δ*u) 0-F 0 0) I
    exact (hFc.comp (f:=fun u => (δ*u,(0:ℝ))) (s:=I) (by fun_prop) (fun u hu=>⟨
      abs_le.mp (separatedScaled_abs_le_dot hδ hsδ hu),abs_le.mp hz⟩)).sub continuousOn_const
  have hcontY : ContinuousOn Y I := by
    change ContinuousOn (fun v=>F 0 (η*v)-F 0 0) I
    exact (hFc.comp (f:=fun v => ((0:ℝ),η*v)) (s:=I) (by fun_prop) (fun v hv=>⟨abs_le.mp hz,
      abs_le.mp (separatedScaled_abs_le_dot hη hsη hv)⟩)).sub continuousOn_const
  have hcontX' : ContinuousOn (fun p:ℝ×ℝ=>X p.1) (I×ˢI) :=
    hcontX.comp continuous_fst.continuousOn (fun _ hp=>hp.1)
  have hcontY' : ContinuousOn (fun p:ℝ×ℝ=>Y p.2) (I×ˢI) :=
    hcontY.comp continuous_snd.continuousOn (fun _ hp=>hp.2)
  have hmexpr : M=(fun p=>f p-X p.1-Y p.2) := by
    funext p
    rw [hdecomp p]
    abel
  have hcontM : ContinuousOn M (I×ˢI) := by
    rw [hmexpr]
    exact (hcontf.sub hcontX').sub hcontY'
  have hac : ContinuousOn (fun p:ℝ×ℝ=>a p.1) (I×ˢI) :=
    ha.comp continuous_fst.continuousOn (fun _ hp=>hp.1)
  have hbc : ContinuousOn (fun p:ℝ×ℝ=>b p.2) (I×ˢI) :=
    hb.comp continuous_snd.continuousOn (fun _ hp=>hp.2)
  have hXm : AEStronglyMeasurable (fun u=>a u • X u) μ :=
    ((ha.smul hcontX).integrableOn_compact separatedBumpInterval_compact_dot).aestronglyMeasurable
  have hYm : AEStronglyMeasurable (fun v=>b v • Y v) μ :=
    ((hb.smul hcontY).integrableOn_compact separatedBumpInterval_compact_dot).aestronglyMeasurable
  have hMm : AEStronglyMeasurable (fun p=>(a p.1*b p.2) • M p) (μ.prod μ) := by
    change AEStronglyMeasurable _ ((volume.restrict I).prod (volume.restrict I))
    rw [Measure.prod_restrict]
    exact (((hac.mul hbc).smul hcontM).integrableOn_compact
      (separatedBumpInterval_compact_dot.prod separatedBumpInterval_compact_dot)).aestronglyMeasurable
  have hX:∀ᵐ u∂μ,‖X u‖≤(D*δ)*|u| := by
    filter_upwards [ae_restrict_mem (μ:=volume) separatedBumpInterval_measurable_dot] with u hu
    have h:=separatedXAxis_bound_dot F Dx (separatedScaled_abs_le_dot hδ hsδ hu)
      (fun t ht=>hDx t 0 ht hz) (hcDx 0 hz) (fun t ht=>hbx t 0 ht hz)
    calc
      _ ≤ D*|δ*u|:=h
      _ = _ := by rw [abs_mul,abs_of_nonneg hδ,mul_assoc]
  have hY:∀ᵐ v∂μ,‖Y v‖≤(D*η)*|v| := by
    filter_upwards [ae_restrict_mem (μ:=volume) separatedBumpInterval_measurable_dot] with v hv
    have h:=separatedYAxis_bound_dot F Dy (separatedScaled_abs_le_dot hη hsη hv)
      (fun t ht=>hDy 0 t hz ht) (hcDy 0 hz) (fun t ht=>hby 0 t hz ht)
    calc
      _ ≤ D*|η*v|:=h
      _ = _ := by rw [abs_mul,abs_of_nonneg hη,mul_assoc]
  have hM:∀ᵐ p∂μ.prod μ,‖M p‖≤(D*δ*η)*|p.1| * |p.2| := by
    change ∀ᵐ p∂(volume.restrict I).prod (volume.restrict I),_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (separatedBumpInterval_measurable_dot.prod separatedBumpInterval_measurable_dot)]
      with p hp
    have h:=separatedMixed_bound_dot F Dx Dxy hcDx hcDxy hDx hDxy hbxy
      (separatedScaled_abs_le_dot hδ hsδ hp.1) (separatedScaled_abs_le_dot hη hsη hp.2)
    calc
      _ ≤ D*|δ*p.1| * |η*p.2|:=h
      _ = _ := by rw [abs_mul,abs_mul,abs_of_nonneg hδ,abs_of_nonneg hη];ring
  let _ : SFinite μ := by unfold μ separatedBumpMeasureDot; infer_instance
  exact separatedWeightedBox_bound_dot μ μ a b f M X Y (D*δ) (D*η) (D*δ*η) hdecomp
    (separatedBump_integrable_dot a ha) (separatedBump_integrable_dot b hb)
    (separatedBumpMoment_integrable_dot a ha) (separatedBumpMoment_integrable_dot b hb)
    hXm hYm hMm hX hY hM

#print axioms separatedBumpInterval_compact_dot
#print axioms separatedBumpInterval_measurable_dot
#print axioms separatedBump_abs_dot
#print axioms separatedScaled_abs_le_dot
#print axioms separatedBump_integrable_dot
#print axioms separatedBumpMoment_integrable_dot
#print axioms separatedBumpScalar_full_integral_dot
#print axioms separatedBumpMoment_full_integral_dot
#print axioms separatedScaledBox_full_integral_dot
#print axioms separatedScaledBox_bound_dot
end Wigner.SupplementPV

