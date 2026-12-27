module
public import WignerSteinStreetVectorKernelDot
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

@[expose] public section

/-! # Raw measurable convolution is the actual integrated L² action

For a jointly measurable, measure-preserving family and an
integrable weight, the pointwise scalar integral on a measurable
L¹∩L² input is integrable by genuine product Fubini. Pair the
vectorwise integrated L² operator against finite-measure
indicators to identify every restricted integral. Mathlib's
σ-finite uniqueness from finite set integrals then gives the
actual a.e. equality and L² membership, not an asserted
pointwise evaluation of an L²-valued Bochner integral.

Both paper StreetEstimate inputs are supported on finite windows,
so the additional L¹ condition is proved below from their actual
L² mass and support. All measure restrictions are applied only
after the global identification. -/
noncomputable section
namespace WignerPaperISteinStreet
open MeasureTheory Set Filter Complex
open scoped ENNReal InnerProductSpace

section RawAction
variable {X P:Type*} [MeasurableSpace X] [MeasurableSpace P]
  (μ:Measure X) (ν:Measure P) [SigmaFinite μ] [SigmaFinite ν]

abbrev RawL2Dot := Lp ℂ 2 μ

def rawRightActionDot (T:P→X→X) (hT:∀ p,MeasurePreserving (T p) μ μ)
    (p:P) : RawL2Dot μ→L[ℂ]RawL2Dot μ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (T p) (hT p)).toContinuousLinearMap

theorem rawRightAction_norm_dot (T:P→X→X) (hT:∀ p,MeasurePreserving (T p) μ μ)
    (p:P) (v:RawL2Dot μ) : ‖rawRightActionDot μ T hT p v‖=‖v‖ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (T p) (hT p)).norm_map v

def rawRightKernelDot (K:P→ℂ) (hK:Integrable K ν)
    (T:P→X→X) (hT:∀ p,MeasurePreserving (T p) μ μ)
    (hStrong:∀ v:RawL2Dot μ,AEStronglyMeasurable (fun p=>rawRightActionDot μ T hT p v) ν) :
    VectorKernelDot ν (RawL2Dot μ) where
  weight:=K
  action:=rawRightActionDot μ T hT
  integrable_weight:=hK
  stronglyMeasurable_apply:=hStrong
  contractive p v:=(rawRightAction_norm_dot μ T hT p v).le

def rawRightShiftDot (K:P→ℂ) (T:P→X→X) (F:X→ℂ) (x:X) : ℂ :=
  ∫ p,K p*F (T p x) ∂ν

theorem rawRightAction_toLp_ae_dot (T:P→X→X) (hT:∀ p,MeasurePreserving (T p) μ μ)
    (p:P) {F:X→ℂ} (hF:MemLp F 2 μ) :
    (rawRightActionDot μ T hT p (hF.toLp F):X→ℂ)=ᵐ[μ]fun x=>F (T p x) := by
  change (Lp.compMeasurePreserving (T p) (hT p) (hF.toLp F):X→ℂ)=ᵐ[μ]_
  rw [Lp.toLp_compMeasurePreserving hF (hT p)]
  exact (hF.comp_measurePreserving (hT p)).coeFn_toLp

theorem rawRight_joint_integrable_dot {K:P→ℂ} (hKm:Measurable K) (hK:Integrable K ν)
    (T:P→X→X) (hTm:Measurable (fun z:P×X=>T z.1 z.2))
    (hT:∀ p,MeasurePreserving (T p) μ μ)
    {F:X→ℂ} (hFm:Measurable F) (hF:Integrable F μ) :
    Integrable (fun z:P×X=>K z.1*F (T z.1 z.2)) (ν.prod μ) := by
  let G:=fun z:P×X=>K z.1*F (T z.1 z.2)
  have hG:Measurable G:=(hKm.comp measurable_fst).mul (hFm.comp hTm)
  apply (integrable_prod_iff hG.aestronglyMeasurable).2
  refine ⟨Filter.Eventually.of_forall ?_,?_⟩
  · intro p
    have hpF:Integrable (fun x=>F (T p x)) μ:=by
      apply (integrable_map_measure hFm.aestronglyMeasurable (hT p).measurable.aemeasurable).mp
      rw [(hT p).map_eq]
      exact hF
    exact hpF.const_mul (K p)
  · have hNorm(p:P):(∫ x,‖G (p,x)‖ ∂μ)=‖K p‖*(∫ x,‖F x‖ ∂μ):=by
      simp only [G,norm_mul,integral_const_mul]
      have hi:=integral_map_of_stronglyMeasurable (μ:=μ) (hT p).measurable hFm.norm.stronglyMeasurable
      rw [(hT p).map_eq] at hi
      rw [←hi]
    simp_rw [hNorm]
    exact hK.norm.mul_const _

theorem rawRightShift_integrable_dot {K:P→ℂ} (hKm:Measurable K) (hK:Integrable K ν)
    (T:P→X→X) (hTm:Measurable (fun z:P×X=>T z.1 z.2))
    (hT:∀ p,MeasurePreserving (T p) μ μ)
    {F:X→ℂ} (hFm:Measurable F) (hF:Integrable F μ) :
    Integrable (rawRightShiftDot ν K T F) μ := by
  have hG:=rawRight_joint_integrable_dot μ ν hKm hK T hTm hT hFm hF
  exact hG.integral_prod_right

def rawIndicatorLpDot (s:Set X) (hs:MeasurableSet s) (hsm:μ s<∞) : RawL2Dot μ :=
  (memLp_indicator_const (μ:=μ) 2 hs.nullMeasurableSet (1:ℂ) (Or.inr hsm.ne)).toLp
    (s.indicator (fun _=>1))

theorem rawIndicatorLp_inner_dot (s:Set X) (hs:MeasurableSet s) (hsm:μ s<∞)
    (v:RawL2Dot μ) :
    ⟪rawIndicatorLpDot μ s hs hsm,v⟫_ℂ=∫ x in s,v x ∂μ := by
  rw [MeasureTheory.L2.inner_def,←integral_indicator hs]
  have hAE:(rawIndicatorLpDot μ s hs hsm:X→ℂ)=ᵐ[μ]s.indicator (fun _=>1):=
    MemLp.coeFn_toLp _
  apply integral_congr_ae
  filter_upwards [hAE] with x hx
  rw [hx,RCLike.inner_apply']
  by_cases hxs:x∈s <;> simp [hxs]

/-- Literal pointwise scalar integral equals the integrated Hilbert
operator as an a.e. function. The proof uses no pointwise evaluation
functional on L². -/
theorem rawRightShift_eq_integratedKernel_ae_dot
    {K:P→ℂ} (hKm:Measurable K) (hK:Integrable K ν)
    (T:P→X→X) (hTm:Measurable (fun z:P×X=>T z.1 z.2))
    (hT:∀ p,MeasurePreserving (T p) μ μ)
    (hStrong:∀ v:RawL2Dot μ,AEStronglyMeasurable (fun p=>rawRightActionDot μ T hT p v) ν)
    {F:X→ℂ} (hFm:Measurable F) (hF1:Integrable F μ) (hF2:MemLp F 2 μ) :
    rawRightShiftDot ν K T F=ᵐ[μ]
      (integratedKernelDot (rawRightKernelDot μ ν K hK T hT hStrong) (hF2.toLp F):X→ℂ) := by
  let U:=integratedKernelDot (rawRightKernelDot μ ν K hK T hT hStrong) (hF2.toLp F)
  let G:=fun z:P×X=>K z.1*F (T z.1 z.2)
  have hG:Integrable G (ν.prod μ):=rawRight_joint_integrable_dot μ ν hKm hK T hTm hT hFm hF1
  have hR:Integrable (rawRightShiftDot ν K T F) μ:=
    rawRightShift_integrable_dot μ ν hKm hK T hTm hT hFm hF1
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro s hs hsm
    exact hR.integrableOn
  · intro s hs hsm
    have hfin:IsFiniteMeasure (μ.restrict s):=⟨by simpa [Measure.restrict_apply_univ] using hsm⟩
    exact ((Lp.memLp U).restrict s).integrable (by norm_num)
  · intro s hs hsm
    have hG' : Integrable G (ν.prod (μ.restrict s)):=by
      rw [←Measure.restrict_univ (μ:=ν),Measure.prod_restrict]
      exact hG.integrableOn
    have hraw:(∫ x in s,rawRightShiftDot ν K T F x ∂μ)=
        ∫ p,K p*(∫ x in s,F (T p x) ∂μ) ∂ν := by
      change (∫ x,∫ p,G (p,x) ∂ν ∂μ.restrict s)=_
      rw [←integral_prod_symm _ hG',integral_prod _ hG']
      apply integral_congr_ae
      filter_upwards with p
      exact integral_const_mul (K p) (fun x=>F (T p x))
    have hU:(∫ x in s,U x ∂μ)=
        ∫ p,K p*(∫ x in s,F (T p x) ∂μ) ∂ν := by
      rw [←rawIndicatorLp_inner_dot μ s hs hsm U]
      unfold U
      rw [integratedKernel_inner_dot]
      apply integral_congr_ae
      filter_upwards with p
      change K p*⟪rawIndicatorLpDot μ s hs hsm,
        rawRightActionDot μ T hT p (hF2.toLp F)⟫_ℂ=_
      rw [rawIndicatorLp_inner_dot μ s hs hsm]
      congr 1
      exact integral_congr_ae (ae_restrict_of_ae (rawRightAction_toLp_ae_dot μ T hT p hF2))
    exact hraw.trans hU.symm

theorem rawRightShift_memLp_dot
    {K:P→ℂ} (hKm:Measurable K) (hK:Integrable K ν)
    (T:P→X→X) (hTm:Measurable (fun z:P×X=>T z.1 z.2))
    (hT:∀ p,MeasurePreserving (T p) μ μ)
    (hStrong:∀ v:RawL2Dot μ,AEStronglyMeasurable (fun p=>rawRightActionDot μ T hT p v) ν)
    {F:X→ℂ} (hFm:Measurable F) (hF1:Integrable F μ) (hF2:MemLp F 2 μ) :
    MemLp (rawRightShiftDot ν K T F) 2 μ := by
  have h:=rawRightShift_eq_integratedKernel_ae_dot μ ν hKm hK T hTm hT hStrong hFm hF1 hF2
  exact (memLp_congr_ae h).mpr (Lp.memLp _)

end RawAction

section Mass
variable {X:Type*} [MeasurableSpace X] (μ:Measure X)

def rawL2MassDot (F:X→ℂ) : ℝ≥0∞ := ∫⁻ x,ENNReal.ofReal (‖F x‖^2) ∂μ

theorem rawL2Mass_congr_ae_dot {F G:X→ℂ} (h:F=ᵐ[μ]G) :
    rawL2MassDot μ F=rawL2MassDot μ G := by
  apply lintegral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

theorem rawL2Mass_finite_iff_dot {F:X→ℂ} (hF:AEStronglyMeasurable F μ) :
    rawL2MassDot μ F<∞ ↔ MemLp F 2 μ := by
  have h:=memLp_iff_lintegral_rpow_eNorm_lt_top
    (p:=(2:ℝ≥0∞)) (by norm_num) (by norm_num) hF
  rw [show (∫⁻ x,‖F x‖ₑ ^ (2:ℝ≥0∞).toReal ∂μ)=rawL2MassDot μ F by
    unfold rawL2MassDot
    apply lintegral_congr
    intro x
    rw [show (2:ℝ≥0∞).toReal=(2:ℕ) by norm_num,ENNReal.rpow_natCast,
      ←ofReal_norm,ENNReal.ofReal_pow (norm_nonneg _)]] at h
  exact h.symm

theorem rawL2Mass_eq_normSq_dot (v:RawL2Dot μ) :
    rawL2MassDot μ v=ENNReal.ofReal (‖v‖^2) := by
  have hv:rawL2MassDot μ v<∞:=(rawL2Mass_finite_iff_dot μ (Lp.aestronglyMeasurable v)).2
    (Lp.memLp v)
  have h:=MeasureTheory.L2.integral_inner_eq_sq_eLpNorm (𝕜:=ℂ) v
  rw [←MeasureTheory.L2.inner_def,inner_self_eq_norm_sq_to_K] at h
  have hr:=congrArg Complex.re h
  simp only [RCLike.ofReal_eq_complex_ofReal, ←Complex.ofReal_pow, Complex.ofReal_re] at hr
  have he:(∫⁻ x,(‖v x‖₊:ℝ≥0∞)^(2:ℝ) ∂μ)=rawL2MassDot μ v:=by
    unfold rawL2MassDot
    apply lintegral_congr
    intro x
    rw [show (2:ℝ)=(2:ℕ) by norm_num,ENNReal.rpow_natCast,
      ←eNorm_eq_nnNorm,←ofReal_norm,ENNReal.ofReal_pow (norm_nonneg _)]
  rw [he] at hr
  rw [←ENNReal.ofReal_toReal hv.ne,←hr]

theorem rawL2Mass_support_dot {F:X→ℂ} {s:Set X} (hs:MeasurableSet s)
    (hSupp:Function.support F⊆s) :
    rawL2MassDot (μ.restrict s) F=rawL2MassDot μ F := by
  unfold rawL2MassDot
  rw [←lintegral_indicator hs]
  apply lintegral_congr
  intro x
  by_cases hx:x∈s
  · simp [hx]
  · have hzero:F x=0:=by by_contra h;exact hx (hSupp h)
    simp [hx,hzero]

theorem rawInput_memLp_integrable_of_window_dot {F:X→ℂ} (hF:Measurable F)
    {s:Set X} (hs:MeasurableSet s) (hsm:μ s<∞)
    (hSupp:Function.support F⊆s) (hMass:rawL2MassDot (μ.restrict s) F≠∞) :
    MemLp F 2 μ ∧ Integrable F μ := by
  have hMass':rawL2MassDot μ F<∞:=(rawL2Mass_support_dot μ hs hSupp) ▸ hMass.lt_top
  have hF2:MemLp F 2 μ:=(rawL2Mass_finite_iff_dot μ hF.aestronglyMeasurable).1 hMass'
  have hfin:IsFiniteMeasure (μ.restrict s):=⟨by simpa [Measure.restrict_apply_univ] using hsm⟩
  have hF1:IntegrableOn F s μ:=(hF2.restrict s).integrable (by norm_num)
  have hEq:s.indicator F=F:=by
    funext x
    by_cases hx:x∈s
    · simp [hx]
    · have hz:F x=0:=by by_contra h;exact hx (hSupp h)
      simp [hx,hz]
  exact ⟨hF2,by rw [←hEq];exact (integrable_indicator_iff hs).2 hF1⟩

end Mass

section Window
variable {X P:Type*} [MeasurableSpace X] [MeasurableSpace P]
  (μ:Measure X) (ν:Measure P) [SigmaFinite μ] [SigmaFinite ν]

/-- Actual raw output mass bound; localization to an arbitrary
output window is legitimate after the a.e. global identification. -/
theorem rawRightShift_window_bound_dot
    {K:P→ℂ} (hKm:Measurable K) (hK:Integrable K ν)
    (T:P→X→X) (hTm:Measurable (fun z:P×X=>T z.1 z.2))
    (hT:∀ p,MeasurePreserving (T p) μ μ)
    (hStrong:∀ v:RawL2Dot μ,AEStronglyMeasurable (fun p=>rawRightActionDot μ T hT p v) ν)
    {L:ℝ} (hL:0≤L)
    (hOp:‖integratedKernelDot (rawRightKernelDot μ ν K hK T hT hStrong)‖≤L)
    {F:X→ℂ} (hFm:Measurable F) {s o:Set X}
    (hs:MeasurableSet s) (hsm:μ s<∞)
    (hSupp:Function.support F⊆s) (hMass:rawL2MassDot (μ.restrict s) F≠∞) :
    rawL2MassDot (μ.restrict o) (rawRightShiftDot ν K T F)≤
      ENNReal.ofReal (L^2)*rawL2MassDot (μ.restrict s) F := by
  obtain ⟨hF2,hF1⟩:=rawInput_memLp_integrable_of_window_dot μ hFm hs hsm hSupp hMass
  let v:=hF2.toLp F
  let A:=integratedKernelDot (rawRightKernelDot μ ν K hK T hT hStrong)
  have hAE:=rawRightShift_eq_integratedKernel_ae_dot μ ν hKm hK T hTm hT hStrong hFm hF1 hF2
  have hnorm:‖A v‖≤L*‖v‖:=(A.le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))
  have hin:rawL2MassDot μ F=ENNReal.ofReal (‖v‖^2):=
    (rawL2Mass_congr_ae_dot μ hF2.coeFn_toLp.symm).trans (rawL2Mass_eq_normSq_dot μ v)
  calc
    _≤rawL2MassDot μ (rawRightShiftDot ν K T F):=lintegral_mono' Measure.restrict_le_self le_rfl
    _=rawL2MassDot μ (A v):=rawL2Mass_congr_ae_dot μ hAE
    _=ENNReal.ofReal (‖A v‖^2):=rawL2Mass_eq_normSq_dot μ (A v)
    _≤ENNReal.ofReal ((L*‖v‖)^2):=ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hnorm _)
    _=ENNReal.ofReal (L^2)*rawL2MassDot (μ.restrict s) F:=by
      rw [rawL2Mass_support_dot μ hs hSupp,hin,mul_pow,ENNReal.ofReal_mul (sq_nonneg L)]

/-- Outside nonzero weights, the action may be clamped or
regularized freely; the literal raw pointwise scalar integral
is unchanged. -/
theorem rawRightShift_congr_on_weight_dot {K:P→ℂ} {T G:P→X→X} {F:X→ℂ}
    (h:∀ p,K p≠0→∀ x,T p x=G p x) :
    rawRightShiftDot ν K T F=rawRightShiftDot ν K G F := by
  funext x
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp:K p=0
  · simp [hp]
  · rw [h p hp x]

end Window

#print axioms rawRightAction_toLp_ae_dot
#print axioms rawRight_joint_integrable_dot
#print axioms rawRightShift_integrable_dot
#print axioms rawIndicatorLp_inner_dot
#print axioms rawRightShift_eq_integratedKernel_ae_dot
#print axioms rawRightShift_memLp_dot
#print axioms rawL2Mass_finite_iff_dot
#print axioms rawL2Mass_eq_normSq_dot
#print axioms rawInput_memLp_integrable_of_window_dot
#print axioms rawRightShift_window_bound_dot
#print axioms rawRightShift_congr_on_weight_dot
end WignerPaperISteinStreet
end
