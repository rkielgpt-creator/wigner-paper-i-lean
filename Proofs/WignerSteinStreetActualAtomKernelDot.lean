module
public import WignerSteinStreetOrderedVectorKernelDot
public import WignerSteinStreetAmbientRightActionDot
public import WignerSteinStreetActualScalarProfileBoundsDot

@[expose] public section
/-! The actual one-atom two-coordinate operator on the author's
Euclidean ambient L². A separate central-coordinate scale is kept:
for the author modeMatrix e(t)=symmetric e(2πt₁)(2πt₂), this realizes
the literal unmodulated central translation t, while the tangent
analysis uses the scaled matrix parameters. It is a homomorphism on
the augmented group and has no effect on the norm estimates. -/
noncomputable section
namespace WignerPaperISteinStreet
open MeasureTheory Matrix Complex Set
open scoped Matrix Matrix.Norms.Operator ENNReal InnerProductSpace InnerProduct ContDiff ComplexConjugate

def centerScaleDot (c : ℝ) (G : Aug) : Aug := (G.1,c • G.2)

theorem centerScale_mul_dot (c : ℝ) (G H : Aug) :
    centerScaleDot c (groupMul G H)=groupMul (centerScaleDot c G) (centerScaleDot c H) := by
  simp [centerScaleDot,groupMul,smul_add]

theorem centerScale_one_dot (c : ℝ) : centerScaleDot c groupOne=groupOne := by
  simp [centerScaleDot,groupOne]

theorem centerScale_continuous_dot (c : ℝ) : Continuous (centerScaleDot c) :=
  continuous_fst.prodMk ((continuous_const (y:=c)).smul continuous_snd)

theorem centerScale_contDiff_dot (c : ℝ) : ContDiff ℝ ∞ (centerScaleDot c) :=
  contDiff_fst.prodMk ((contDiff_const (c:=c)).smul contDiff_snd)

def actualAtomGroupDot (inverse : Bool) (c e δ η : ℝ) (p : ℝ×ℝ) : AmbientUnitDot :=
  if inverse then
    ⟨centerScaleDot c (gammaInv e δ η p.1 p.2),gammaInv_det_one_dot e δ η p.1 p.2⟩
  else
    ⟨centerScaleDot c (gamma e δ η p.1 p.2),gamma_det_one_dot e δ η p.1 p.2⟩

theorem actualAtomGroup_continuous_dot (inverse : Bool) (c e δ η : ℝ) :
    Continuous (actualAtomGroupDot inverse c e δ η) := by
  cases inverse
  · exact ((centerScale_continuous_dot c).comp
      (gamma_contDiff_dot e δ η).continuous).subtype_mk _
  · exact ((centerScale_continuous_dot c).comp
      ((gamma_contDiff_dot e δ η).continuous.comp
        (continuous_fst.neg.prodMk continuous_snd.neg))).subtype_mk _

theorem ambientUnit_right_inverse_unique_dot (G H : AmbientUnitDot)
    (h : ambientUnitMulDot G H=ambientUnitOneDot) : H=ambientUnitInvDot G := by
  apply Subtype.ext
  have hGH : groupMul G.1 H.1=groupOne :=
    congrArg Subtype.val h
  have hIG : groupMul (ambientUnitInvDot G).1 G.1=groupOne :=
    congrArg Subtype.val (ambientUnitInv_mul_dot G)
  calc
    H.1=groupMul groupOne H.1 := (one_groupMul _).symm
    _=groupMul (groupMul (ambientUnitInvDot G).1 G.1) H.1 := by rw [hIG]
    _=groupMul (ambientUnitInvDot G).1 (groupMul G.1 H.1) := groupMul_assoc _ _ _
    _=(ambientUnitInvDot G).1 := by rw [hGH,groupMul_one]

theorem actualAtomGroup_inverse_dot (c e δ η : ℝ) (p : ℝ×ℝ) :
    actualAtomGroupDot true c e δ η p=
      ambientUnitInvDot (actualAtomGroupDot false c e δ η p) := by
  apply ambientUnit_right_inverse_unique_dot
  apply Subtype.ext
  change groupMul (centerScaleDot c (gamma e δ η p.1 p.2))
    (centerScaleDot c (gammaInv e δ η p.1 p.2))=groupOne
  rw [←centerScale_mul_dot,gamma_inverse,centerScale_one_dot]

def actualAtomWeightDot (inverse : Bool) (ψ χ : ℝ→ℂ) (p : ℝ×ℝ) : ℂ :=
  if inverse then conj (ψ p.1*χ p.2) else ψ p.1*χ p.2

theorem actualAtomWeight_integrable_dot {r A : ℝ} {ψ χ : ℝ→ℂ}
    (hψ : ScalarCancellationProfileDot r A ψ) (hχ : ScalarCancellationProfileDot r A χ)
    (inverse : Bool) : Integrable (actualAtomWeightDot inverse ψ χ) (volume : Measure (ℝ×ℝ)) := by
  have hI:=hψ.integrable.mul_prod hχ.integrable
  cases inverse
  · exact hI
  · exact Complex.conjCLE.toContinuousLinearMap.integrable_comp hI

def actualAtomKernelDot {r A : ℝ} {ψ χ : ℝ→ℂ}
    (hψ : ScalarCancellationProfileDot r A ψ) (hχ : ScalarCancellationProfileDot r A χ)
    (inverse : Bool) (c e δ η : ℝ) :
    VectorKernelDot (volume : Measure (ℝ×ℝ)) AmbientL2Dot where
  weight:=actualAtomWeightDot inverse ψ χ
  action p:=ambientRightCLMDot (actualAtomGroupDot inverse c e δ η p)
  integrable_weight:=actualAtomWeight_integrable_dot hψ hχ inverse
  stronglyMeasurable_apply x:=((ambientRightCLM_continuous_dot x).comp
    (actualAtomGroup_continuous_dot inverse c e δ η)).aestronglyMeasurable
  contractive p x:=(ambientRightCLM_norm_apply_dot _ x).le

theorem actualAtomKernel_action_continuous_dot {r A : ℝ} {ψ χ : ℝ→ℂ}
    (hψ : ScalarCancellationProfileDot r A ψ) (hχ : ScalarCancellationProfileDot r A χ)
    (inverse : Bool) (c e δ η : ℝ) (x : AmbientL2Dot) :
    Continuous (fun p=>(actualAtomKernelDot hψ hχ inverse c e δ η).action p x) :=
  (ambientRightCLM_continuous_dot x).comp (actualAtomGroup_continuous_dot inverse c e δ η)

theorem actualAtomKernel_inverse_action_dot {r A : ℝ} {ψ χ : ℝ→ℂ}
    (hψ : ScalarCancellationProfileDot r A ψ) (hχ : ScalarCancellationProfileDot r A χ)
    (c e δ η : ℝ) (p : ℝ×ℝ) :
    (actualAtomKernelDot hψ hχ true c e δ η).action p=
      ((actualAtomKernelDot hψ hχ false c e δ η).action p).adjoint := by
  change ambientRightCLMDot (actualAtomGroupDot true c e δ η p)=
    (ambientRightCLMDot (actualAtomGroupDot false c e δ η p)).adjoint
  rw [actualAtomGroup_inverse_dot,ambientRightCLM_adjoint_dot]

theorem actualAtomKernel_integrated_adjoint_dot {r A : ℝ} {ψ χ : ℝ→ℂ}
    (hψ : ScalarCancellationProfileDot r A ψ) (hχ : ScalarCancellationProfileDot r A χ)
    (c e δ η : ℝ) :
    (integratedKernelDot (actualAtomKernelDot hψ hχ false c e δ η)).adjoint=
      integratedKernelDot (actualAtomKernelDot hψ hχ true c e δ η) := by
  let K:=actualAtomKernelDot hψ hχ false c e δ η
  let Kinv:=actualAtomKernelDot hψ hχ true c e δ η
  have hadj (p : ℝ×ℝ) : (K.action p).adjoint = Kinv.action p :=
    (actualAtomKernel_inverse_action_dot hψ hχ c e δ η p).symm
  have hM (x : AmbientL2Dot) : AEStronglyMeasurable (fun p=>(K.action p).adjoint x) volume := by
    simp only [hadj]
    exact Kinv.stronglyMeasurable_apply x
  have hC (p : ℝ×ℝ) (x : AmbientL2Dot) : ‖(K.action p).adjoint x‖≤‖x‖ := by
    simp only [hadj]
    exact Kinv.contractive p x
  rw [show (integratedKernelDot K).adjoint=integratedKernelDot (vectorKernelAdjointDot K hM hC)
    from integratedKernel_adjoint_dot K hM hC]
  apply ContinuousLinearMap.ext
  intro x
  rw [integratedKernel_apply_dot,integratedKernel_apply_dot]
  apply integral_congr_ae
  filter_upwards with p
  change conj (ψ p.1*χ p.2) • (K.action p).adjoint x=
    conj (ψ p.1*χ p.2) • Kinv.action p x
  rw [hadj]

theorem actualAtomKernel_norm_bound_dot {r A : ℝ} {ψ χ : ℝ→ℂ}
    (hr : 0<r) (hA : 0≤A) (hψ : ScalarCancellationProfileDot r A ψ)
    (hχ : ScalarCancellationProfileDot r A χ) (inverse : Bool) (c e δ η : ℝ) :
    ‖integratedKernelDot (actualAtomKernelDot hψ hχ inverse c e δ η)‖≤(2*r*A)^2 := by
  apply (integratedKernel_norm_bound_dot _).trans
  have hEq : (fun p : ℝ×ℝ=>‖actualAtomWeightDot inverse ψ χ p‖)=
      fun p=>‖ψ p.1‖*‖χ p.2‖ := by
    funext p
    cases inverse <;> simp [actualAtomWeightDot]
  change (∫ p : ℝ×ℝ,‖actualAtomWeightDot inverse ψ χ p‖)≤(2*r*A)^2
  rw [hEq,Measure.volume_eq_prod,integral_prod_mul (fun t => ‖ψ t‖) (fun t => ‖χ t‖),pow_two]
  exact mul_le_mul (hψ.mass_bound hr hA) (hχ.mass_bound hr hA)
    (integral_nonneg (fun _=>norm_nonneg _)) (by positivity)

#print axioms centerScale_mul_dot
#print axioms actualAtomGroup_inverse_dot
#print axioms actualAtomKernel_action_continuous_dot
#print axioms actualAtomKernel_integrated_adjoint_dot
#print axioms actualAtomKernel_norm_bound_dot
end WignerPaperISteinStreet
