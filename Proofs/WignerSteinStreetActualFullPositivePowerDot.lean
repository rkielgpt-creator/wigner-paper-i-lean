module
public import WignerSteinStreetActualBlockKernelDot
public import WignerSteinStreetAmbientCoefficientSmoothDot
public import WignerSteinStreetActualScalarProfileBoundsDot

@[expose] public section
/-! Exact literal identification of the 80 untouched factors and
one reserved four-factor block with the positive 21st operator power.
The nested finite Pi product weight equals the previously constructed
160-variable scalar amplitude; the ordered group map equals the
actual full physical word, with only the fixed central homomorphism. -/
noncomputable section
namespace WignerPaperISteinStreet
set_option synthInstance.maxSize 8192
attribute [local instance] realPlaneHaar
open MeasureTheory Matrix Complex
open scoped Matrix Matrix.Norms.Operator ENNReal InnerProductSpace InnerProduct BigOperators

def actualFourBlockUnitDot (c e dj hj dk hk : ℝ) (p : Fin 4→BlockParam) : AmbientUnitDot :=
  orderedAmbientUnitDot 4 (fun i=>actualBlockUnitDot c e dj hj dk hk (p i))

theorem actualFourBlockUnit_val_dot (c e dj hj dk hk : ℝ) (p : Fin 4→BlockParam) :
    (actualFourBlockUnitDot c e dj hj dk hk p).1=
      centerScaleDot c (fourBlocks e dj hj dk hk p) := by
  rw [actualFourBlockUnitDot,orderedAmbientUnit_four_val_dot]
  simp [actualBlockUnit_val_dot,fourBlocks,product4,centerScale_mul_dot]

def actualFullUnitDot (c e dj hj dk hk : ℝ) (p : FullParam) : AmbientUnitDot :=
  orderedAmbientUnitDot 5 (fun i=>actualFourBlockUnitDot c e dj hj dk hk (p i))

theorem actualFullUnit_val_dot (c e dj hj dk hk : ℝ) (p : FullParam) :
    (actualFullUnitDot c e dj hj dk hk p).1=
      centerScaleDot c (fullProduct e dj hj dk hk p) := by
  rw [actualFullUnitDot,orderedAmbientUnit_five_val_dot]
  simp [actualFourBlockUnit_val_dot,fullProduct,product5,product4,centerScale_mul_dot]

theorem fullScalarProfile_pair_dot (ψj χj ψk χk : ℝ→ℂ) (p : FullParam)
    (i : Fin 5) (j k : Fin 4) :
    (∏ b : Bool,fullScalarProfileDot ψj χj ψk χk (i,j,k,b)
      (fullScalarExtractDot (i,j,k,b) p)) =
      (![actualAtomWeightDot true ψj χj,actualAtomWeightDot false ψk χk,
        actualAtomWeightDot true ψk χk,actualAtomWeightDot false ψj χj] k)
        (p i j k) := by
  fin_cases k <;>
    simp [Fintype.prod_bool,fullScalarProfileDot,fullScalarExtract_apply_dot,
      actualAtomWeightDot,map_mul,mul_comm]

theorem fullWordAmplitude_split_dot (ψj χj ψk χk : ℝ→ℂ) (p : FullParam) :
    fullWordAmplitudeDot ψj χj ψk χk p=
      ∏ i : Fin 5,∏ j : Fin 4,blockAmplitudeDot ψj χj ψk χk (p i j) := by
  unfold fullWordAmplitudeDot FullScalarIndexDot
  simp_rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  simp_rw [fullScalarProfile_pair_dot]
  simp [blockAmplitudeDot,Fin.prod_univ_four]

section Literal
variable {r A : ℝ} {ψj χj ψk χk : ℝ→ℂ}
  (hψj : ScalarCancellationProfileDot r A ψj) (hχj : ScalarCancellationProfileDot r A χj)
  (hψk : ScalarCancellationProfileDot r A ψk) (hχk : ScalarCancellationProfileDot r A χk)
  (c e dj hj dk hk : ℝ)

theorem actualFourBlockKernel_weight_dot (p : Fin 4→BlockParam) :
    (actualFourBlockKernelDot hψj hχj hψk hχk c e dj hj dk hk).weight p=
      ∏ j : Fin 4,blockAmplitudeDot ψj χj ψk χk (p j) := by
  change (∏ j : Fin 4,(actualBlockKernelDot hψj hχj hψk hχk c e dj hj dk hk).weight (p j))=_
  simp_rw [actualBlockKernel_weight_dot]

theorem actualFullKernel_weight_dot (p : FullParam) :
    (actualFullKernelDot hψj hχj hψk hχk c e dj hj dk hk).weight p=
      fullWordAmplitudeDot ψj χj ψk χk p := by
  change (∏ i : Fin 5,(actualFourBlockKernelDot hψj hχj hψk hχk c e dj hj dk hk).weight (p i))=_
  simp_rw [actualFourBlockKernel_weight_dot]
  exact (fullWordAmplitude_split_dot ψj χj ψk χk p).symm

theorem actualFourBlockKernel_action_dot (p : Fin 4→BlockParam) (x : AmbientL2Dot) :
    (actualFourBlockKernelDot hψj hχj hψk hχk c e dj hj dk hk).action p x=
      ambientRightCLMDot (actualFourBlockUnitDot c e dj hj dk hk p) x := by
  exact orderedKernelAction_ambient_dot 4 _
    (fun _=>actualBlockUnitDot c e dj hj dk hk)
    (fun _ p=>ContinuousLinearMap.ext (actualBlockKernel_action_dot
      hψj hχj hψk hχk c e dj hj dk hk p)) p x

theorem actualFullKernel_action_dot (p : FullParam) (x : AmbientL2Dot) :
    (actualFullKernelDot hψj hχj hψk hχk c e dj hj dk hk).action p x=
      ambientRightCLMDot (actualFullUnitDot c e dj hj dk hk p) x := by
  exact orderedKernelAction_ambient_dot 5 _
    (fun _=>actualFourBlockUnitDot c e dj hj dk hk)
    (fun _ p=>ContinuousLinearMap.ext (actualFourBlockKernel_action_dot
      hψj hχj hψk hχk c e dj hj dk hk p)) p x

theorem actualFullKernel_continuous_dot (x : AmbientL2Dot) :
    Continuous (fun p=>(actualFullKernelDot hψj hχj hψk hχk c e dj hj dk hk).action p x) :=
  orderedKernelAction_continuous_dot 5 _
    (fun _ y=>actualFourBlockKernel_continuous_dot hψj hχj hψk hχk c e dj hj dk hk y) x

/-- The central homomorphism is applied to the *test coefficient*, so
the normalized matrix word used for the determinant and smoothing
analysis remains untouched. This bounded continuous complex-valued
function has exactly the physical scalar coefficient at every
determinant-one word element. -/
def actualWordCoefficientTestDot (c : ℝ) (v x : AmbientL2Dot) (G : Aug) : ℂ :=
  ambientCoefficientExtensionDot v x (centerScaleDot c G)

theorem actualWordCoefficientTest_continuous_dot (c : ℝ) (v x : AmbientL2Dot) :
    Continuous (actualWordCoefficientTestDot c v x) :=
  (ambientCoefficientExtension_continuous_dot v x).comp (centerScale_continuous_dot c)

theorem actualWordCoefficientTest_bound_dot (c : ℝ) (v x : AmbientL2Dot) (G : Aug) :
    ‖actualWordCoefficientTestDot c v x G‖≤‖v‖*‖x‖ :=
  ambientCoefficientExtension_bound_dot v x _

/-- Complete positive word coefficient, grouped as the reserved four
factors and twenty untouched blocks. This uses actual Fubini and
actual group multiplication, not a bound on a hypothetical operator. -/
theorem actualBlockFull_positive_power_inner_dot (v x : AmbientL2Dot) :
    let Tj:=integratedKernelDot (actualAtomKernelDot hψj hχj false c e dj hj)
    let Tk:=integratedKernelDot (actualAtomKernelDot hψk hχk false c e dk hk)
    ⟪v,(((Tj.adjoint*Tk)*(Tk.adjoint*Tj))^21) x⟫_ℂ=
      ∫ pq : BlockParam×FullParam,
        (blockAmplitudeDot ψj χj ψk χk pq.1*fullWordAmplitudeDot ψj χj ψk χk pq.2)*
          actualWordCoefficientTestDot c v x
            (groupMul (blockProduct e dj hj dk hk pq.1) (fullProduct e dj hj dk hk pq.2)) := by
  dsimp only
  let B:=actualBlockKernelDot hψj hχj hψk hχk c e dj hj dk hk
  let W:=actualFullKernelDot hψj hχj hψk hχk c e dj hj dk hk
  have hStrong (z : AmbientL2Dot) : AEStronglyMeasurable
      (fun pq : BlockParam×FullParam=>B.action pq.1 (W.action pq.2 z))
      (volume : Measure (BlockParam×FullParam)) := by
    exact ((contractiveFamily_continuous_eval_dot B.action
      (actualBlockKernel_continuous_dot hψj hχj hψk hχk c e dj hj dk hk) B.contractive).comp
      (continuous_fst.prodMk ((actualFullKernel_continuous_dot
        hψj hχj hψk hχk c e dj hj dk hk z).comp continuous_snd))).aestronglyMeasurable
  have hB := actualBlockKernel_integrated_dot hψj hχj hψk hχk c e dj hj dk hk
  have hW := actualFullKernel_integrated_dot hψj hχj hψk hχk c e dj hj dk hk
  rw [←hB,show (integratedKernelDot B)^21=
      integratedKernelDot B*integratedKernelDot W by rw [hW,pow_succ']]
  change ⟪v,integratedKernelDot B (integratedKernelDot W x)⟫_ℂ=_
  rw [integratedKernel_prod_inner_dot B W hStrong]
  apply integral_congr_ae
  filter_upwards with pq
  change (B.weight pq.1*W.weight pq.2)*⟪v,B.action pq.1 (W.action pq.2 x)⟫_ℂ=_
  rw [actualBlockKernel_weight_dot,actualFullKernel_weight_dot,
    actualBlockKernel_action_dot,actualFullKernel_action_dot,←ambientRightCLM_mul_dot]
  have he : (ambientUnitMulDot (actualBlockUnitDot c e dj hj dk hk pq.1)
      (actualFullUnitDot c e dj hj dk hk pq.2)).1=centerScaleDot c
      (groupMul (blockProduct e dj hj dk hk pq.1) (fullProduct e dj hj dk hk pq.2)) := by
    simp [ambientUnitMulDot,actualBlockUnit_val_dot,actualFullUnit_val_dot,centerScale_mul_dot]
  congr 1
  rw [actualWordCoefficientTestDot,←he,ambientCoefficientExtension_unit_dot]
  rfl

end Literal

#print axioms fullWordAmplitude_split_dot
#print axioms actualFullUnit_val_dot
#print axioms actualFullKernel_weight_dot
#print axioms actualFullKernel_action_dot
#print axioms actualBlockFull_positive_power_inner_dot
end WignerPaperISteinStreet
