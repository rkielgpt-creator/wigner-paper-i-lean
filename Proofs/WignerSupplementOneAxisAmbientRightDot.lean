module
public import WignerSupplementOneAxisPhysicalWordDot
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-! # Actual one-axis additive Haar regular representation

This is the author's M×ℝ ambient product, with M = real 2×2
matrices, not the abstract chart's measure. The row-block
determinant proof is the same genuine linear right-action
calculation as Trace's two-coordinate ambient representation.
The last coordinate is the original physical time. -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix WignerPaperISteinStreet Flandrin.Graph Flandrin.Graph.MatrixStreet
  MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.Operator Flandrin.Graph.MatrixStreet ENNReal InnerProductSpace ComplexConjugate

abbrev LineAmbient := M×ℝ
abbrev LineAmbientUnit := {G : LineAmbient // G.1.det=1}

def lineAmbientOne : LineAmbientUnit := ⟨((1:M),0),by simp⟩

def lineAmbientMul (G H:LineAmbientUnit) : LineAmbientUnit :=
  ⟨lineModeProduct G.1 H.1,by simp [lineModeProduct,Matrix.det_mul,G.2,H.2]⟩

def lineAmbientInv (G:LineAmbientUnit) : LineAmbientUnit :=
  ⟨(G.1.1.adjugate,-G.1.2),by simp [Matrix.det_adjugate,G.2]⟩

theorem lineAmbientInv_exact_dot (G:LineAmbientUnit) :
    (lineAmbientInv G).1=lineModeInverse G.1 := by
  apply Prod.ext
  · change G.1.1.adjugate=G.1.1⁻¹
    have hu:IsUnit G.1.1.det:=by rw [G.2];exact isUnit_one
    calc
      _=(G.1.1.adjugate*G.1.1)*G.1.1⁻¹:=by
        rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,Matrix.mul_one]
      _=_:=by rw [Matrix.adjugate_mul,G.2,one_smul,Matrix.one_mul]
  · rfl

theorem lineAmbientMul_inv_dot (G:LineAmbientUnit) :
    lineAmbientMul G (lineAmbientInv G)=lineAmbientOne := by
  apply Subtype.ext
  apply Prod.ext
  · change G.1.1*G.1.1.adjugate=1
    rw [Matrix.mul_adjugate,G.2,one_smul]
  · simp [lineAmbientMul,lineAmbientInv,lineAmbientOne,lineModeProduct]

theorem lineAmbientInv_mul_dot (G:LineAmbientUnit) :
    lineAmbientMul (lineAmbientInv G) G=lineAmbientOne := by
  apply Subtype.ext
  apply Prod.ext
  · change G.1.1.adjugate*G.1.1=1
    rw [Matrix.adjugate_mul,G.2,one_smul]
  · simp [lineAmbientMul,lineAmbientInv,lineAmbientOne,lineModeProduct]

def lineAmbientRightMatrixLinear (G : M) : M→ₗ[ℝ]M where
  toFun X:=X*G
  map_add' _ _:=Matrix.add_mul _ _ _
  map_smul' _ _:=Matrix.smul_mul _ _ _

theorem lineAmbientRightMatrixLinear_det_dot (G : M) :
    (lineAmbientRightMatrixLinear G).det=G.det^2 := by
  have he:lineAmbientRightMatrixLinear G=
      LinearMap.pi (fun i:Fin 2=>G.vecMulLinear.comp (LinearMap.proj i)) := by
    apply LinearMap.ext
    intro X
    ext i j
    rfl
  have hd:G.vecMulLinear.det=G.det:=by
    rw [←LinearMap.det_toMatrix',Matrix.toMatrix'_vecMulLinear,Matrix.det_transpose]
  rw [he]
  exact (LinearMap.det_pi (fun _ : Fin 2 => G.vecMulLinear)).trans (by simp [hd])

abbrev lineAmbientMeasure : Measure LineAmbient :=
  (Measure.addHaar : Measure M).prod (volume : Measure ℝ)

theorem lineAmbientRightMatrix_preserves_dot (G:M) (hG:G.det=1) :
    MeasurePreserving (fun X:M=>X*G) (Measure.addHaar:Measure M) Measure.addHaar := by
  let L:=lineAmbientRightMatrixLinear G
  have hH : (Measure.addHaar : Measure M).IsAddHaarMeasure := inferInstance
  have hL:L.det=1:=by simp [L,lineAmbientRightMatrixLinear_det_dot,hG]
  have hMap:=@Measure.map_linearMap_addHaar_eq_smul_addHaar M _ _ matrixMeasurable matrixBorel _ (Measure.addHaar:Measure M) hH L
    (by rw [hL];exact one_ne_zero)
  exact (show MeasurePreserving L (Measure.addHaar:Measure M) Measure.addHaar from
    ⟨L.continuous_of_finiteDimensional.measurable,by simpa [hL] using hMap⟩)

theorem lineAmbientRight_preserves_dot (G:LineAmbientUnit) :
    MeasurePreserving (fun X:LineAmbient=>lineModeProduct X G.1) lineAmbientMeasure lineAmbientMeasure := by
  exact (lineAmbientRightMatrix_preserves_dot G.1.1 G.2).prod
    (measurePreserving_add_right (volume:Measure ℝ) G.1.2)

abbrev LineAmbientH := Lp ℂ 2 lineAmbientMeasure

def lineAmbientRightIso (G:LineAmbientUnit) : LineAmbientH→ₗᵢ[ℂ]LineAmbientH :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (lineAmbientRight_preserves_dot G)

def lineAmbientRightCLM (G:LineAmbientUnit) : LineAmbientH→L[ℂ]LineAmbientH :=
  (lineAmbientRightIso G).toContinuousLinearMap

theorem lineAmbientRightCLM_apply_dot (G:LineAmbientUnit) (f:LineAmbientH) :
    lineAmbientRightCLM G f=Lp.compMeasurePreserving _ (lineAmbientRight_preserves_dot G) f:=rfl

theorem lineAmbientRightCLM_norm_apply_dot (G:LineAmbientUnit) (f:LineAmbientH) :
    ‖lineAmbientRightCLM G f‖=‖f‖:=(lineAmbientRightIso G).norm_map f

theorem lineAmbientRightCLM_norm_le_dot (G:LineAmbientUnit) :
    ‖lineAmbientRightCLM G‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun f=>by rw [lineAmbientRightCLM_norm_apply_dot,one_mul])

theorem lineAmbientRightCLM_inner_dot (G:LineAmbientUnit) (f g:LineAmbientH) :
    ⟪lineAmbientRightCLM G f,lineAmbientRightCLM G g⟫_ℂ=⟪f,g⟫_ℂ :=
  (lineAmbientRightIso G).inner_map_map f g

theorem lineAmbientRightCLM_one_dot (f:LineAmbientH) : lineAmbientRightCLM lineAmbientOne f=f := by
  simp [lineAmbientRightCLM_apply_dot,lineAmbientOne,lineModeProduct]
  exact Lp.compMeasurePreserving_id_apply f

theorem lineAmbientRightCLM_mul_dot (G H:LineAmbientUnit) (f:LineAmbientH) :
    lineAmbientRightCLM (lineAmbientMul G H) f=lineAmbientRightCLM G (lineAmbientRightCLM H f) := by
  simpa only [lineAmbientRightCLM_apply_dot,lineAmbientMul,Function.comp_def,lineModeProduct_assoc_dot]
    using Lp.compMeasurePreserving_comp_apply f
      (lineAmbientRight_preserves_dot H) (lineAmbientRight_preserves_dot G)

theorem lineAmbientRightCLM_adjoint_dot (G:LineAmbientUnit) :
    (lineAmbientRightCLM G).adjoint=lineAmbientRightCLM (lineAmbientInv G) := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_left]
  have he:lineAmbientRightCLM G (lineAmbientRightCLM (lineAmbientInv G) f)=f:=by
    rw [←lineAmbientRightCLM_mul_dot,lineAmbientMul_inv_dot,lineAmbientRightCLM_one_dot]
  calc
    _=⟪lineAmbientRightCLM G (lineAmbientRightCLM (lineAmbientInv G) f),
      lineAmbientRightCLM G g⟫_ℂ := congrArg (fun x=>⟪x,lineAmbientRightCLM G g⟫_ℂ) he.symm
    _=_:=lineAmbientRightCLM_inner_dot G _ _

theorem lineAmbientRightCLM_continuous_dot (f:LineAmbientH) :
    Continuous (fun G:LineAmbientUnit=>lineAmbientRightCLM G f) := by
  let F:C(LineAmbientUnit×LineAmbient,LineAmbient):=
    ⟨fun p=>lineModeProduct p.2 p.1.1,by unfold lineModeProduct;fun_prop⟩
  let g:=F.curry
  exact (continuous_const:Continuous (fun _:LineAmbientUnit=>f)).compMeasurePreservingLp
    g.continuous (fun G=>lineAmbientRight_preserves_dot G) (by norm_num)

#print axioms lineAmbientInv_exact_dot
#print axioms lineAmbientMul_inv_dot
#print axioms lineAmbientRightMatrixLinear_det_dot
#print axioms lineAmbientRightMatrix_preserves_dot
#print axioms lineAmbientRight_preserves_dot
#print axioms lineAmbientRightCLM_norm_apply_dot
#print axioms lineAmbientRightCLM_mul_dot
#print axioms lineAmbientRightCLM_adjoint_dot
#print axioms lineAmbientRightCLM_continuous_dot
end Wigner.SupplementLine
end
