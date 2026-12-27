module
public import WignerSteinStreetDirectWordSupportDot
public import WignerSteinStreetCompactParameterIBPDot
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-! Actual group tangent and multiplication for singular-safe moving-path
parameter smoothing. The separate fixed-exponential exploration remains
in the prior archived source; the direct proof uses genuine rational
Cayley word paths and arbitrary selected parameter directions. -/
noncomputable section
namespace WignerPaperISteinStreet
open Matrix NormedSpace Complex MeasureTheory
open scoped Matrix Matrix.Norms.Operator BigOperators ContDiff

def actualRightTangentLinearDot (G:Aug) : Aug →ₗ[ℝ] Aug where
  toFun V := (V.1*G.1,V.2)
  map_add' V W := by ext <;> simp [add_mul]
  map_smul' t V := by ext <;> simp [smul_mul_assoc]

def actualLeftTangentLinearDot (G:Aug) : Aug →ₗ[ℝ] Aug where
  toFun V := (G.1*V.1,V.2)
  map_add' V W := by ext <;> simp [mul_add]
  map_smul' t V := by ext <;> simp [mul_smul_comm]

def actualRightTangentDot (G:Aug) : Aug →L[ℝ] Aug :=
  (actualRightTangentLinearDot G).toContinuousLinearMap

def actualLeftTangentDot (G:Aug) : Aug →L[ℝ] Aug :=
  (actualLeftTangentLinearDot G).toContinuousLinearMap

theorem actualRightTangent_apply_dot (G V:Aug) :
    actualRightTangentDot G V=(V.1*G.1,V.2) := rfl

theorem actualLeftTangent_apply_dot (G V:Aug) :
    actualLeftTangentDot G V=(G.1*V.1,V.2) := rfl

theorem actualFixedLeft_hasFDerivAt_dot (G H:Aug) :
    HasFDerivAt (groupMul G) (actualLeftTangentDot G) H := by
  have he : groupMul G = (fun W=>actualLeftTangentDot G W+(0,G.2)) := by
    funext W
    simp [groupMul,actualLeftTangent_apply_dot,add_comm]
  rw [he]
  exact (actualLeftTangentDot G).hasFDerivAt.add_const _

theorem actualGroupMul_contDiff_dot (n:ℕ∞ω) :
    ContDiff ℝ n (fun GH:Aug×Aug=>groupMul GH.1 GH.2) := by
  have hF : ContDiff ℝ n (fun GH:Aug×Aug=>GH.1.1) := contDiff_fst.comp contDiff_fst
  have hG : ContDiff ℝ n (fun GH:Aug×Aug=>GH.2.1) := contDiff_fst.comp contDiff_snd
  have hM : ContDiff ℝ n (fun GH:Aug×Aug=>GH.1.1*GH.2.1) := by
    simp_rw [← matrixMulCLM_apply_dot]
    exact (matrixMulCLMDot.contDiff.comp hF).clm_apply hG
  exact hM.prodMk ((contDiff_snd.comp contDiff_fst).add (contDiff_snd.comp contDiff_snd))

/-- The exact regularized adjugate relation, after composing actual
right tangents with ANY linear test differential. No determinant
nonvanishing assumption and no replacement of the group by ℝ⁵. -/
theorem regularizedActualRightTangent_dot {F:Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B:V5→L[ℝ] Aug) (D:Aug→L[ℝ] F) (G:Aug) (W:M5)
    {ε:ℝ} (hε:0<ε) (u:V5) :
    (∑ j:Fin 5,safeAdjugateVecDot ε W u j •
      D (actualRightTangentDot G (B (W*ᵥPi.single j 1)))) =
      safeThetaDot ε W.det • D (actualRightTangentDot G (B u)) := by
  let C:=D.comp ((actualRightTangentDot G).comp B)
  change (∑ j:Fin 5,safeAdjugateVecDot ε W u j • C (W*ᵥPi.single j 1)) =
    safeThetaDot ε W.det • C u
  calc
    _ = C (∑ j:Fin 5,safeAdjugateVecDot ε W u j • (W*ᵥPi.single j 1)) := by
      rw [map_sum]
      simp only [map_smul]
    _ = C (W*ᵥsafeAdjugateVecDot ε W u) := by rw [←mulVec_single_cols]
    _ = _ := by rw [safeAdjugate_identity_dot hε,map_smul]

#print axioms actualFixedLeft_hasFDerivAt_dot
#print axioms actualGroupMul_contDiff_dot
#print axioms regularizedActualRightTangent_dot
end WignerPaperISteinStreet
