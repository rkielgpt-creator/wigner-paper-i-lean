module
public import WignerSteinStreetActualTestDerivativeDot
public import SupplementGraphStreetProjection
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section
/-! The actual ambient regular action used by the specialized
two-variable scalar estimate. On M×ℝ² it is (X,z)↦(XG,z+c),
with determinant-one G. Right multiplication acts independently on
the two matrix rows, so its real Jacobian is det(G)^2=1. This gives
the author's actual additive Haar × volume, not a substituted
unimodular-group measure. The action is norm-preserving and strongly
continuous on L², and multiplication has the correct right-action
composition orientation. -/
noncomputable section
namespace WignerPaperISteinStreet
open Flandrin.Graph.MatrixStreet Matrix MeasureTheory Filter Set
open scoped Flandrin.Graph.MatrixStreet Matrix Matrix.Norms.Operator ENNReal InnerProductSpace

theorem cx_det_one_dot (e x : ℝ) : (cx e x).det=1 := by
  have hd : (cx e x).det=u x^2+v x^2 := by
    simp only [cx,A_entries,Matrix.det_fin_two]
    norm_num [b]
    ring
  rw [hd,u_sq_add_v_sq]

theorem half_det_one_dot (e y : ℝ) : (half e y).det=1 := by
  have hd : (half e y).det=h0 y^2+h1 y^2 := by
    simp only [half,B_entries,Matrix.det_fin_two]
    norm_num [b]
    ring
  rw [hd,h1]
  calc
    _=(den y)*h0 y^2 := by unfold den; ring
    _=1 := by rw [h0_sq,mul_inv_cancel₀ (den_pos y).ne']

theorem gamma_det_one_dot (e δ η x y : ℝ) : (gamma e δ η x y).1.det=1 := by
  simp [gamma,symmetric,Matrix.det_mul,cx_det_one_dot,half_det_one_dot]

theorem gammaInv_det_one_dot (e δ η x y : ℝ) : (gammaInv e δ η x y).1.det=1 :=
  gamma_det_one_dot e δ η (-x) (-y)

/-- Work with the actual augmented group as a subtype, without
introducing any abstract representation or extra structural axioms. -/
abbrev AmbientUnitDot := {G : Aug // G.1.det=1}

def ambientUnitOneDot : AmbientUnitDot := ⟨groupOne,by simp [groupOne]⟩

def ambientUnitMulDot (G H : AmbientUnitDot) : AmbientUnitDot :=
  ⟨groupMul G.1 H.1,by simp [groupMul,Matrix.det_mul,G.2,H.2]⟩

def ambientUnitInvDot (G : AmbientUnitDot) : AmbientUnitDot :=
  ⟨(G.1.1.adjugate,-G.1.2),by simp [Matrix.det_adjugate,G.2]⟩

theorem ambientUnitMul_inv_dot (G : AmbientUnitDot) :
    ambientUnitMulDot G (ambientUnitInvDot G)=ambientUnitOneDot := by
  apply Subtype.ext
  apply Prod.ext
  · change G.1.1*G.1.1.adjugate=1
    rw [Matrix.mul_adjugate,G.2,one_smul]
  · simp [ambientUnitMulDot,ambientUnitInvDot,ambientUnitOneDot,groupMul,groupOne];rfl

theorem ambientUnitInv_mul_dot (G : AmbientUnitDot) :
    ambientUnitMulDot (ambientUnitInvDot G) G=ambientUnitOneDot := by
  apply Subtype.ext
  apply Prod.ext
  · change G.1.1.adjugate*G.1.1=1
    rw [Matrix.adjugate_mul,G.2,one_smul]
  · simp [ambientUnitMulDot,ambientUnitInvDot,ambientUnitOneDot,groupMul,groupOne];rfl

def ambientRightMatrixLinearDot (G : M) : M→ₗ[ℝ]M where
  toFun X:=X*G
  map_add' _ _:=Matrix.add_mul _ _ _
  map_smul' _ _:=Matrix.smul_mul _ _ _

theorem ambientRightMatrixLinear_apply_dot (G X : M) :
    ambientRightMatrixLinearDot G X=X*G:=rfl

theorem ambientRightMatrixLinear_det_dot (G : M) :
    (ambientRightMatrixLinearDot G).det=G.det^2 := by
  have he : ambientRightMatrixLinearDot G=
      LinearMap.pi (fun i : Fin 2 => G.vecMulLinear.comp (LinearMap.proj i)) := by
    apply LinearMap.ext
    intro X
    ext i j
    rfl
  have hd : G.vecMulLinear.det=G.det := by
    rw [←LinearMap.det_toMatrix',Matrix.toMatrix'_vecMulLinear,Matrix.det_transpose]
  rw [he]
  exact (LinearMap.det_pi (fun _ : Fin 2 => G.vecMulLinear)).trans (by simp [hd])

local instance ambientMatrixCompactDot : LocallyCompactSpace M :=
  inferInstanceAs (LocallyCompactSpace (Fin 2→Fin 2→ℝ))
local instance ambientMatrixSigmaCompactDot : SigmaCompactSpace M :=
  inferInstanceAs (SigmaCompactSpace (Fin 2→Fin 2→ℝ))

abbrev ambientMeasureDot : Measure Aug :=
  (Measure.addHaar : Measure M).prod (volume : Measure (ℝ×ℝ))

theorem ambientRightMatrix_preserves_dot (G : M) (hG : G.det=1) :
    MeasurePreserving (fun X : M => X*G) (Measure.addHaar : Measure M) Measure.addHaar := by
  let L:=ambientRightMatrixLinearDot G
  have hL : L.det=1 := by simp [L,ambientRightMatrixLinear_det_dot,hG]
  have hH : (Measure.addHaar : Measure M).IsAddHaarMeasure := inferInstance
  have hMap := @Measure.map_linearMap_addHaar_eq_smul_addHaar M _ _ matrixMeasurable matrixBorel _ (Measure.addHaar:Measure M) hH L (by rw [hL]; exact one_ne_zero)
  have hm : MeasurePreserving L (Measure.addHaar : Measure M) Measure.addHaar :=
    ⟨L.continuous_of_finiteDimensional.measurable,by simpa [hL] using hMap⟩
  exact hm

theorem ambientRight_preserves_dot (G : AmbientUnitDot) :
    MeasurePreserving (fun X : Aug => groupMul X G.1) ambientMeasureDot ambientMeasureDot := by
  have hM:=ambientRightMatrix_preserves_dot G.1.1 G.2
  have hZ : MeasurePreserving (fun z : ℝ×ℝ => z + G.1.2) volume volume :=
    (measurePreserving_add_right (volume : Measure ℝ) G.1.2.1).prod
      (measurePreserving_add_right (volume : Measure ℝ) G.1.2.2)
  exact hM.prod hZ

abbrev AmbientL2Dot := MeasureTheory.Lp ℂ 2 ambientMeasureDot

def ambientRightIsoDot (G : AmbientUnitDot) : AmbientL2Dot→ₗᵢ[ℂ]AmbientL2Dot :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (ambientRight_preserves_dot G)

def ambientRightCLMDot (G : AmbientUnitDot) : AmbientL2Dot→L[ℂ]AmbientL2Dot :=
  (ambientRightIsoDot G).toContinuousLinearMap

theorem ambientRightCLM_apply_dot (G : AmbientUnitDot) (f : AmbientL2Dot) :
    ambientRightCLMDot G f=Lp.compMeasurePreserving _ (ambientRight_preserves_dot G) f := rfl

theorem ambientRightCLM_norm_apply_dot (G : AmbientUnitDot) (f : AmbientL2Dot) :
    ‖ambientRightCLMDot G f‖=‖f‖ := (ambientRightIsoDot G).norm_map f

theorem ambientRightCLM_inner_dot (G : AmbientUnitDot) (f g : AmbientL2Dot) :
    ⟪ambientRightCLMDot G f,ambientRightCLMDot G g⟫_ℂ=⟪f,g⟫_ℂ :=
  (ambientRightIsoDot G).inner_map_map f g

theorem ambientRightCLM_one_dot (f : AmbientL2Dot) :
    ambientRightCLMDot ambientUnitOneDot f=f := by
  simp [ambientRightCLM_apply_dot,ambientUnitOneDot,groupMul_one]
  exact Lp.compMeasurePreserving_id_apply f

theorem ambientRightCLM_mul_dot (G H : AmbientUnitDot) (f : AmbientL2Dot) :
    ambientRightCLMDot (ambientUnitMulDot G H) f=
      ambientRightCLMDot G (ambientRightCLMDot H f) := by
  simpa only [ambientRightCLM_apply_dot,ambientUnitMulDot,Function.comp_def,groupMul_assoc]
    using Lp.compMeasurePreserving_comp_apply f
      (ambientRight_preserves_dot H) (ambientRight_preserves_dot G)

theorem ambientRightCLM_adjoint_dot (G : AmbientUnitDot) :
    (ambientRightCLMDot G).adjoint=ambientRightCLMDot (ambientUnitInvDot G) := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_left]
  have he : ambientRightCLMDot G (ambientRightCLMDot (ambientUnitInvDot G) f)=f := by
    rw [←ambientRightCLM_mul_dot,ambientUnitMul_inv_dot,ambientRightCLM_one_dot]
  calc
    _=⟪ambientRightCLMDot G (ambientRightCLMDot (ambientUnitInvDot G) f),
      ambientRightCLMDot G g⟫_ℂ := congrArg (fun x=>⟪x,ambientRightCLMDot G g⟫_ℂ) he.symm
    _=_ := ambientRightCLM_inner_dot G _ _

theorem ambientRightCLM_continuous_dot (f : AmbientL2Dot) :
    Continuous (fun G : AmbientUnitDot => ambientRightCLMDot G f) := by
  let F : C(AmbientUnitDot×Aug,Aug):=
    ⟨fun p=>groupMul p.2 p.1.1,
      (actualGroupMul_contDiff_dot 1).continuous.comp
        (continuous_snd.prodMk (continuous_subtypeVal.comp continuous_fst))⟩
  let g:=F.curry
  exact (continuous_const : Continuous (fun _ : AmbientUnitDot=>f)).compMeasurePreservingLp
    g.continuous (fun G=>ambientRight_preserves_dot G) (by norm_num)

#print axioms gamma_det_one_dot
#print axioms ambientRightMatrixLinear_det_dot
#print axioms ambientRightMatrix_preserves_dot
#print axioms ambientRight_preserves_dot
#print axioms ambientRightCLM_norm_apply_dot
#print axioms ambientRightCLM_mul_dot
#print axioms ambientRightCLM_adjoint_dot
#print axioms ambientRightCLM_continuous_dot
end WignerPaperISteinStreet
