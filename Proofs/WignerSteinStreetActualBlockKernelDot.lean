module
public import WignerSteinStreetActualAtomKernelDot

@[expose] public section
/-! Actual rank-one independent four-factor block γj*γkγk*γj,
and the twenty untouched blocks forming the eighty-factor convolution.
The generic Pi Fubini theorem is instantiated with the actual nested
parameter coordinates, actual profile products, and actual matrix
actions. No anonymous positive power or abstract convolution
measure replaces the physical word. -/
noncomputable section
namespace WignerPaperISteinStreet
open MeasureTheory Matrix Complex
open scoped Matrix Matrix.Norms.Operator ENNReal InnerProductSpace InnerProduct BigOperators

def orderedAmbientUnitDot : (n : ℕ)→(Fin n→AmbientUnitDot)→AmbientUnitDot :=
  Nat.rec (motive:=fun n=>(Fin n→AmbientUnitDot)→AmbientUnitDot)
    (fun _=>ambientUnitOneDot)
    (fun n rec G=>ambientUnitMulDot (G 0) (rec (fun i=>G i.succ)))

theorem orderedAmbientUnit_four_val_dot (G : Fin 4→AmbientUnitDot) :
    (orderedAmbientUnitDot 4 G).1=product4 (G 0).1 (G 1).1 (G 2).1 (G 3).1 := by
  change groupMul (G 0).1 (groupMul (G 1).1
    (groupMul (G 2).1 (groupMul (G 3).1 groupOne))) = _
  rw [groupMul_one]
  simp only [product4,groupMul_assoc]

theorem orderedAmbientUnit_five_val_dot (G : Fin 5→AmbientUnitDot) :
    (orderedAmbientUnitDot 5 G).1=product5 (G 0).1 (G 1).1 (G 2).1 (G 3).1 (G 4).1 := by
  change groupMul (G 0).1 (groupMul (G 1).1
    (groupMul (G 2).1 (groupMul (G 3).1 (groupMul (G 4).1 groupOne)))) = _
  rw [groupMul_one]
  simp only [product5,product4,groupMul_assoc]

theorem orderedKernelAction_ambient_dot {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (n : ℕ) (K : Fin n→VectorKernelDot μ AmbientL2Dot)
    (G : Fin n→P→AmbientUnitDot)
    (hG : ∀ i p,(K i).action p=ambientRightCLMDot (G i p))
    (p : Fin n→P) (x : AmbientL2Dot) :
    orderedKernelActionDot n K p x=ambientRightCLMDot
      (orderedAmbientUnitDot n (fun i=>G i (p i))) x := by
  induction n generalizing x with
  | zero => simp [orderedKernelActionDot,orderedAmbientUnitDot,ambientRightCLM_one_dot]
  | succ n ih =>
    change (K 0).action (p 0)
      (orderedKernelActionDot n (fun i=>K i.succ) (fun i=>p i.succ) x)=_
    rw [hG,ih (fun i=>K i.succ) (fun i=>G i.succ) (fun i p=>hG _ _) (fun i=>p i.succ),
      ←ambientRightCLM_mul_dot]
    rfl

section Block
variable {r A : ℝ} {ψj χj ψk χk : ℝ→ℂ}
  (hψj : ScalarCancellationProfileDot r A ψj) (hχj : ScalarCancellationProfileDot r A χj)
  (hψk : ScalarCancellationProfileDot r A ψk) (hχk : ScalarCancellationProfileDot r A χk)
  (c e dj hj dk hk : ℝ)

def actualBlockFamilyDot : Fin 4→VectorKernelDot (volume : Measure (ℝ×ℝ)) AmbientL2Dot :=
  ![actualAtomKernelDot hψj hχj true c e dj hj,
    actualAtomKernelDot hψk hχk false c e dk hk,
    actualAtomKernelDot hψk hχk true c e dk hk,
    actualAtomKernelDot hψj hχj false c e dj hj]

theorem actualBlockFamily_continuous_dot (i : Fin 4) (x : AmbientL2Dot) :
    Continuous (fun p=>(actualBlockFamilyDot hψj hχj hψk hχk c e dj hj dk hk i).action p x) := by
  fin_cases i
  · exact actualAtomKernel_action_continuous_dot hψj hχj true c e dj hj x
  · exact actualAtomKernel_action_continuous_dot hψk hχk false c e dk hk x
  · exact actualAtomKernel_action_continuous_dot hψk hχk true c e dk hk x
  · exact actualAtomKernel_action_continuous_dot hψj hχj false c e dj hj x

def actualBlockGroupFamilyDot (c e dj hj dk hk : ℝ) : Fin 4→(ℝ×ℝ)→AmbientUnitDot :=
  ![actualAtomGroupDot true c e dj hj,actualAtomGroupDot false c e dk hk,
    actualAtomGroupDot true c e dk hk,actualAtomGroupDot false c e dj hj]

theorem actualBlockFamily_action_dot (i : Fin 4) (p : ℝ×ℝ) :
    (actualBlockFamilyDot hψj hχj hψk hχk c e dj hj dk hk i).action p=
      ambientRightCLMDot (actualBlockGroupFamilyDot c e dj hj dk hk i p) := by
  fin_cases i <;> rfl

end Block

def actualBlockUnitDot (c e dj hj dk hk : ℝ) (p : BlockParam) : AmbientUnitDot :=
  orderedAmbientUnitDot 4 (fun i=>actualBlockGroupFamilyDot c e dj hj dk hk i (p i))

theorem actualBlockUnit_val_dot (c e dj hj dk hk : ℝ) (p : BlockParam) :
    (actualBlockUnitDot c e dj hj dk hk p).1=centerScaleDot c (blockProduct e dj hj dk hk p) := by
  rw [actualBlockUnitDot,orderedAmbientUnit_four_val_dot]
  simp [actualBlockGroupFamilyDot,actualAtomGroupDot,blockProduct,product4,centerScale_mul_dot]

def blockAmplitudeDot (ψj χj ψk χk : ℝ→ℂ) (p : BlockParam) : ℂ :=
  actualAtomWeightDot true ψj χj (p 0)*actualAtomWeightDot false ψk χk (p 1)*
  actualAtomWeightDot true ψk χk (p 2)*actualAtomWeightDot false ψj χj (p 3)

section Kernels
variable {r A : ℝ} {ψj χj ψk χk : ℝ→ℂ}
  (hψj : ScalarCancellationProfileDot r A ψj) (hχj : ScalarCancellationProfileDot r A χj)
  (hψk : ScalarCancellationProfileDot r A ψk) (hχk : ScalarCancellationProfileDot r A χk)
  (c e dj hj dk hk : ℝ)

def actualBlockKernelDot : VectorKernelDot (volume : Measure BlockParam) AmbientL2Dot :=
  orderedVectorKernelDot 4 (actualBlockFamilyDot hψj hχj hψk hχk c e dj hj dk hk)
    (actualBlockFamily_continuous_dot hψj hχj hψk hχk c e dj hj dk hk)

theorem actualBlockKernel_weight_dot (p : BlockParam) :
    (actualBlockKernelDot hψj hχj hψk hχk c e dj hj dk hk).weight p=
      blockAmplitudeDot ψj χj ψk χk p := by
  simp [actualBlockKernelDot,orderedVectorKernelDot,Fin.prod_univ_four,
    actualBlockFamilyDot,blockAmplitudeDot,actualAtomKernelDot]

theorem actualBlockKernel_action_dot (p : BlockParam) (x : AmbientL2Dot) :
    (actualBlockKernelDot hψj hχj hψk hχk c e dj hj dk hk).action p x=
      ambientRightCLMDot (actualBlockUnitDot c e dj hj dk hk p) x :=
  orderedKernelAction_ambient_dot 4
    (actualBlockFamilyDot hψj hχj hψk hχk c e dj hj dk hk)
    (actualBlockGroupFamilyDot c e dj hj dk hk)
    (actualBlockFamily_action_dot hψj hχj hψk hχk c e dj hj dk hk) p x

theorem actualBlockKernel_continuous_dot (x : AmbientL2Dot) :
    Continuous (fun p=>(actualBlockKernelDot hψj hχj hψk hχk c e dj hj dk hk).action p x) :=
  orderedKernelAction_continuous_dot 4
    (actualBlockFamilyDot hψj hχj hψk hχk c e dj hj dk hk)
    (actualBlockFamily_continuous_dot hψj hχj hψk hχk c e dj hj dk hk) x

theorem actualBlockKernel_integrated_dot :
    let Tj:=integratedKernelDot (actualAtomKernelDot hψj hχj false c e dj hj)
    let Tk:=integratedKernelDot (actualAtomKernelDot hψk hχk false c e dk hk)
    integratedKernelDot (actualBlockKernelDot hψj hχj hψk hχk c e dj hj dk hk)=
      (Tj.adjoint*Tk)*(Tk.adjoint*Tj) := by
  dsimp only
  rw [actualBlockKernelDot,integratedOrderedKernel_eq_dot]
  simp only [orderedIntegratedKernelDot,actualBlockFamilyDot,Matrix.cons_val_zero,
    Matrix.cons_val_succ,ContinuousLinearMap.comp_id]
  change integratedKernelDot (actualAtomKernelDot hψj hχj true c e dj hj)*
    (integratedKernelDot (actualAtomKernelDot hψk hχk false c e dk hk)*
      (integratedKernelDot (actualAtomKernelDot hψk hχk true c e dk hk)*
        integratedKernelDot (actualAtomKernelDot hψj hχj false c e dj hj)))=_
  rw [←actualAtomKernel_integrated_adjoint_dot hψj hχj,
    ←actualAtomKernel_integrated_adjoint_dot hψk hχk,mul_assoc]

def actualFourBlockKernelDot :
    VectorKernelDot (volume : Measure (Fin 4→BlockParam)) AmbientL2Dot :=
  orderedVectorKernelDot 4 (fun _=>actualBlockKernelDot hψj hχj hψk hχk c e dj hj dk hk)
    (fun _=>actualBlockKernel_continuous_dot hψj hχj hψk hχk c e dj hj dk hk)

theorem actualFourBlockKernel_continuous_dot (x : AmbientL2Dot) :
    Continuous (fun p=>(actualFourBlockKernelDot hψj hχj hψk hχk c e dj hj dk hk).action p x) :=
  orderedKernelAction_continuous_dot 4 _
    (fun _ y=>actualBlockKernel_continuous_dot hψj hχj hψk hχk c e dj hj dk hk y) x

def actualFullKernelDot : VectorKernelDot (volume : Measure FullParam) AmbientL2Dot :=
  orderedVectorKernelDot 5 (fun _=>actualFourBlockKernelDot hψj hχj hψk hχk c e dj hj dk hk)
    (fun _=>actualFourBlockKernel_continuous_dot hψj hχj hψk hχk c e dj hj dk hk)

/-- Repetition power of the same vector-kernel integral, with all
parameters still independent. -/
theorem orderedIntegratedKernel_const_dot {P H : Type*} [MeasurableSpace P]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μ : Measure P} (n : ℕ) (K : VectorKernelDot μ H) :
    orderedIntegratedKernelDot n (fun _=>K)=(integratedKernelDot K)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change integratedKernelDot K*orderedIntegratedKernelDot n (fun _=>K)=_
    rw [ih,pow_succ']

theorem actualFullKernel_integrated_dot :
    integratedKernelDot (actualFullKernelDot hψj hχj hψk hχk c e dj hj dk hk)=
      (integratedKernelDot (actualBlockKernelDot hψj hχj hψk hχk c e dj hj dk hk))^20 := by
  rw [actualFullKernelDot,integratedOrderedKernel_eq_dot,orderedIntegratedKernel_const_dot,
    actualFourBlockKernelDot,integratedOrderedKernel_eq_dot,orderedIntegratedKernel_const_dot,
    ←pow_mul]

end Kernels

#print axioms orderedKernelAction_ambient_dot
#print axioms actualBlockUnit_val_dot
#print axioms actualBlockKernel_weight_dot
#print axioms actualBlockKernel_action_dot
#print axioms actualBlockKernel_integrated_dot
#print axioms actualFullKernel_integrated_dot
end WignerPaperISteinStreet
