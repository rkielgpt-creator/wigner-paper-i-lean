module
public import WignerSupplementOneAxisFourFubiniDot
public import WignerSteinStreetVectorKernelDot

@[expose] public section

/-! # Actual one-axis integrated atoms and the five-factor moment

Integrals are vectorwise Hilbert integrals of the actual additive-
Haar right action. We use the generic, independently drafted
VectorKernelDot construction. The fourfold alternating operator
word is identified exactly with the four-coordinate word kernel by
Fubini; the fine factor is appended on the right, not permuted.
The only coefficient test is the actual L² matrix coefficient
extension proved above. -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix WignerPaperISteinStreet Flandrin.Graph Flandrin.Graph.MatrixStreet
  MeasureTheory Set Filter Metric Complex
open scoped Matrix Matrix.Norms.Operator Flandrin.Graph.MatrixStreet ContDiff Topology ENNReal InnerProductSpace ComplexConjugate

section Atoms
variable (e a:ℝ) (ha:0≤a)
  (hreg:∀ u∈sphere (0:ℝ×ℝ) 1,∀ t:ℝ,|t|≤a→
    IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) u t).det)
  (u:sphere (0:ℝ×ℝ) 1)

def lineAtomKernel (s:ℝ) (β:ℝ→ℂ) (hβ:Integrable β volume) (inv:Bool) :
    VectorKernelDot (volume:Measure ℝ) LineAmbientH where
  weight:=lineSignedBump β inv
  action:=fun t=>lineAmbientRightCLM (lineUnitFactor e a ha hreg u (s*t) inv)
  integrable_weight:=lineSignedBump_integrable_dot hβ inv
  stronglyMeasurable_apply w:=
    ((lineAmbientRightCLM_continuous_dot w).comp'
      ((lineUnitFactor_continuous_dot e a ha hreg inv).comp' (show Continuous (fun t:ℝ => (u,s*t)) from by fun_prop))).aestronglyMeasurable
  contractive t w:=(lineAmbientRightCLM_norm_apply_dot _ _).le

def lineAtomOp (s:ℝ) (β:ℝ→ℂ) (hβ:Integrable β volume) (inv:Bool) :
    LineAmbientH→L[ℂ]LineAmbientH :=
  integratedKernelDot (lineAtomKernel e a ha hreg u s β hβ inv)

theorem lineAtomOp_norm_dot (s:ℝ) (β:ℝ→ℂ) (hβ:Integrable β volume) (inv:Bool) :
    ‖lineAtomOp e a ha hreg u s β hβ inv‖≤∫ t,‖β t‖ := by
  apply (integratedKernel_norm_bound_dot _).trans_eq
  simp only [lineAtomKernel,lineSignedBump_norm_dot]

theorem lineAtomOp_adjoint_dot (s:ℝ) (β:ℝ→ℂ) (hβ:Integrable β volume) :
    (lineAtomOp e a ha hreg u s β hβ false).adjoint=
      lineAtomOp e a ha hreg u s β hβ true := by
  let K:=lineAtomKernel e a ha hreg u s β hβ false
  have hM:∀ w:LineAmbientH,AEStronglyMeasurable (fun p=>(K.action p).adjoint w) volume := by
    intro w
    simp only [K,lineAtomKernel,lineUnitFactor,lineAmbientRightCLM_adjoint_dot]
    exact (lineAtomKernel e a ha hreg u s β hβ true).stronglyMeasurable_apply w
  have hC:∀ p w,‖(K.action p).adjoint w‖≤‖w‖:=by
    intro p w
    simp only [K,lineAtomKernel,lineAmbientRightCLM_adjoint_dot,lineAmbientRightCLM_norm_apply_dot,le_refl]
  change (integratedKernelDot K).adjoint=integratedKernelDot (lineAtomKernel e a ha hreg u s β hβ true)
  rw [integratedKernel_adjoint_dot K hM hC]
  apply ContinuousLinearMap.ext
  intro w
  rw [integratedKernel_apply_dot,integratedKernel_apply_dot]
  apply integral_congr_ae
  filter_upwards with p
  simp [vectorKernelAdjointDot,K,lineAtomKernel,lineSignedBump,lineUnitFactor,lineAmbientRightCLM_adjoint_dot]

/-- Taking a coefficient after any fixed bounded operator commutes
with the true vectorwise integral. -/
theorem lineKernel_inner_after_dot (K:VectorKernelDot (volume:Measure ℝ) LineAmbientH)
    (A:LineAmbientH→L[ℂ]LineAmbientH) (v w:LineAmbientH) :
    ⟪v,A (integratedKernelDot K w)⟫_ℂ=
      ∫ p,K.weight p*⟪v,A (K.action p w)⟫_ℂ := by
  rw [integratedKernel_apply_dot]
  change ((innerSL ℂ v).comp A) (∫ p,K.weight p • K.action p w)=_
  rw [←((innerSL ℂ v).comp A).integral_comp_comm (vectorKernelIntegrable_dot K w)]
  simp [map_smul]

def lineWordKernel (s:ℝ) (β:ℝ→ℂ) (hβ:ContDiff ℝ ∞ β)
    (hS:∀ t,1/2≤|t|→β t=0) (flip:Bool) :
    VectorKernelDot (volume:Measure LineRawPoint) LineAmbientH where
  weight:=lineWordAmplitude β flip
  action:=fun p=>lineAmbientRightCLM (lineUnitWord e a ha hreg u s flip p)
  integrable_weight:=(lineWordAmplitude_smooth_dot β hβ flip).continuous.integrable_of_hasCompactSupport
    (lineWordAmplitude_compact_dot hS flip)
  stronglyMeasurable_apply w:=
    ((lineAmbientRightCLM_continuous_dot w).comp'
      ((lineUnitWord_continuous_dot e a ha hreg s flip).comp'
        (show Continuous (fun p:LineRawPoint => (u,p)) from by fun_prop))).aestronglyMeasurable
  contractive p w:=(lineAmbientRightCLM_norm_apply_dot _ _).le

def lineWordOp (s:ℝ) (β:ℝ→ℂ) (hβ:Integrable β volume) (flip:Bool) :
    LineAmbientH→L[ℂ]LineAmbientH :=
  let T:=lineAtomOp e a ha hreg u s β hβ flip
  let S:=lineAtomOp e a ha hreg u s β hβ (!flip)
  T*S*T*S

theorem lineWordOp_integrated_dot (s:ℝ) (β:ℝ→ℂ) (hβ:ContDiff ℝ ∞ β)
    (hS:∀ t,1/2≤|t|→β t=0) (hI:Integrable β volume) (flip:Bool) :
    lineWordOp e a ha hreg u s β hI flip=
      integratedKernelDot (lineWordKernel e a ha hreg u s β hβ hS flip) := by
  let K0:=lineAtomKernel e a ha hreg u s β hI flip
  let K1:=lineAtomKernel e a ha hreg u s β hI (!flip)
  let W:=lineWordKernel e a ha hreg u s β hβ hS flip
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℂ
  intro v
  rw [integratedKernel_inner_dot]
  change ⟪v,integratedKernelDot K0 (integratedKernelDot K1
    (integratedKernelDot K0 (integratedKernelDot K1 w)))⟫_ℂ=
    ∫ p,W.weight p*⟪v,W.action p w⟫_ℂ
  have hF:Integrable (fun p=>W.weight p*⟪v,W.action p w⟫_ℂ) volume := by
    have hI':=vectorKernelIntegrable_dot W w
    have hi:Integrable (fun p=>(innerSL ℂ v) (W.weight p • W.action p w)) volume :=
      (innerSL ℂ v).integrable_comp hI'
    simpa [inner_smul_right] using hi
  rw [lineFour_integral_iterated_dot hF,integratedKernel_inner_dot]
  apply integral_congr_ae
  filter_upwards with x
  rw [lineKernel_inner_after_dot K1 (K0.action x),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [show K0.action x (K1.action y (integratedKernelDot K0 (integratedKernelDot K1 w)))=
    ((K0.action x).comp (K1.action y)) (integratedKernelDot K0 (integratedKernelDot K1 w)) from rfl]
  rw [lineKernel_inner_after_dot K0 ((K0.action x).comp (K1.action y)),←integral_const_mul,
    ←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [show ((K0.action x).comp (K1.action y)) (K0.action z (integratedKernelDot K1 w))=
    (((K0.action x).comp (K1.action y)).comp (K0.action z)) (integratedKernelDot K1 w) from rfl]
  rw [lineKernel_inner_after_dot K1 (((K0.action x).comp (K1.action y)).comp (K0.action z)),
    ←integral_const_mul,←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [K0,K1,W,lineWordKernel,lineAtomKernel,lineWordAmplitude,lineUnitWord,
    show (![x,y,z,t]:LineRawPoint) 0=x from rfl,show (![x,y,z,t]:LineRawPoint) 1=y from rfl,
    show (![x,y,z,t]:LineRawPoint) 2=z from rfl,show (![x,y,z,t]:LineRawPoint) 3=t from rfl,
    ContinuousLinearMap.comp_apply,lineAmbientRightCLM_mul_dot]
  ring

theorem lineWordFine_pairing_dot (s δ:ℝ) (β γ:ℝ→ℂ) (hβ:ContDiff ℝ ∞ β)
    (hS:∀ t,1/2≤|t|→β t=0) (hI:Integrable β volume)
    (hγ:ContDiff ℝ ∞ γ) (hG:∀ t,1/2≤|t|→γ t=0) (hJ:Integrable γ volume)
    (flip inv:Bool) (v w:LineAmbientH) :
    ⟪v,lineWordOp e a ha hreg u s β hI flip
      (lineAtomOp e a ha hreg u (s*δ) γ hJ inv w)⟫_ℂ=
      lineCrossMoment e a ha hreg u s δ flip inv β γ (lineAmbientTest v w) := by
  let K:=lineWordKernel e a ha hreg u s β hβ hS flip
  let L:=lineAtomKernel e a ha hreg u (s*δ) γ hJ inv
  rw [lineWordOp_integrated_dot e a ha hreg u s β hβ hS hI flip]
  have hK (w:LineAmbientH) : Continuous (fun p=>K.action p w) := by
    have hi := (lineUnitWord_continuous_dot e a ha hreg s flip).comp' (show Continuous (fun p:LineRawPoint => (u,p)) from by fun_prop)
    have hf := (lineAmbientRightCLM_continuous_dot w).comp' hi
    exact hf
  have hL (w:LineAmbientH) : Continuous (fun z=>L.action z w) := by
    have hi := (lineUnitFactor_continuous_dot e a ha hreg inv).comp' (show Continuous (fun t:ℝ => (u,s*δ*t)) from by fun_prop)
    have hf := (lineAmbientRightCLM_continuous_dot w).comp' hi
    exact hf
  have hM:∀ w:LineAmbientH,AEStronglyMeasurable
      (fun p:LineRawPoint×ℝ=>K.action p.1 (L.action p.2 w))
        ((volume:Measure LineRawPoint).prod (volume:Measure ℝ)) := by
    intro w
    have hi := (contractiveFamily_continuous_eval_dot K.action hK K.contractive).comp'
      ((continuous_fst : Continuous (@Prod.fst LineRawPoint ℝ)).prodMk ((hL w).comp' continuous_snd))
    exact hi.aestronglyMeasurable
  change ⟪v,integratedKernelDot K (integratedKernelDot L w)⟫_ℂ=_
  rw [integratedKernel_prod_inner_dot K L hM]
  have hI:Integrable (fun p:LineRawPoint×ℝ=>(K.weight p.1*L.weight p.2)*
      ⟪v,K.action p.1 (L.action p.2 w)⟫_ℂ) ((volume:Measure LineRawPoint).prod (volume:Measure ℝ)):=by
    have hh:=vectorKernelIntegrable_dot (vectorKernelProdDot K L hM) w
    simpa [vectorKernelProdDot,ContinuousLinearMap.comp_apply,inner_smul_right] using
      (innerSL ℂ v).integrable_comp hh
  rw [integral_prod_symm _ hI]
  unfold lineCrossMoment
  apply integral_congr_ae
  filter_upwards with z
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  change (lineWordAmplitude β flip p*lineSignedBump γ inv z)*
      ⟪v,lineAmbientRightCLM (lineUnitWord e a ha hreg u s flip p)
        (lineAmbientRightCLM (lineUnitFactor e a ha hreg u (s*δ*z) inv) w)⟫_ℂ=_
  rw [←lineAmbientRightCLM_mul_dot,lineAmbientTest_unit_dot]
  ring

end Atoms

theorem lineOperator_norm_of_coeff_dot (A:LineAmbientH→L[ℂ]LineAmbientH) {B:ℝ}
    (hB:0≤B) (h:∀ v w,‖⟪v,A w⟫_ℂ‖≤B*‖v‖*‖w‖) : ‖A‖≤B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro w
  by_cases h0:A w=0
  · simp [h0]; positivity
  have hP:=h (A w) w
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg (A w))] at hP
  exact le_of_mul_le_mul_right (by simpa [pow_two,mul_assoc,mul_left_comm, mul_comm] using hP)
    (norm_pos_iff.mpr h0)

#print axioms lineAtomOp_norm_dot
#print axioms lineAtomOp_adjoint_dot
#print axioms lineKernel_inner_after_dot
#print axioms lineWordOp_integrated_dot
#print axioms lineWordFine_pairing_dot
#print axioms lineOperator_norm_of_coeff_dot
end Wigner.SupplementLine
end
