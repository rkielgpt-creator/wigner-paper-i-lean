module

public import WignerSupplementPureBigradedBracketWordsDot
public import WignerSupplementActualPureTaylorSampleDataDot

@[expose] public section
noncomputable section
open Set
open scoped BigOperators

namespace Wigner.SupplementPV.AnalyticWordControlDot
open WignerPaperISteinStreet

/-- The existing bounded normalized bracket has exactly the Lie
bracket of the genuine finite basis coordinates, for arbitrary vectors,
not just for selected basis generators. -/
theorem paperActualNormalizedBracket_basis_eq_dot {L : Type*} {m : ℕ}
    [LieRing L] [LieAlgebra ℝ L] (b : Module.Basis (Fin m) ℝ L)
    (x y : Fin m → ℝ) :
    paperNormalizedBracketCLMDot (paperBasisAdOperatorDot b) x y =
      b.equivFun ⁅b.equivFun.symm x,b.equivFun.symm y⁆ := by
  calc
    _ = ∑ i : Fin m, x i • paperBasisAdOperatorDot b i y :=
      paperNormalizedBracketCLM_apply_dot _ _ _
    _ = b.equivFun (∑ i : Fin m, x i • ⁅b i,b.equivFun.symm y⁆) := by
      simp only [paperBasisAdOperator_apply_dot,map_sum,map_smul]
    _ = _ := by
      apply congrArg b.equivFun
      rw [b.equivFun_symm_apply x]
      change (∑ i : Fin m, x i • ⁅b i,b.equivFun.symm y⁆) =
        paperLiePureBracketDot (∑ i : Fin m, x i • b i) (b.equivFun.symm y)
      simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
        paperLiePureBracket_apply_dot]

/-- Jacobi for the exact transported normalized bracket. No
approximate group or arbitrary Lie structure on a limiting parameter
array is introduced. -/
theorem paperActualNormalizedBracket_commutator_dot {L : Type*} {m : ℕ}
    [LieRing L] [LieAlgebra ℝ L] (b : Module.Basis (Fin m) ℝ L) (x y : Fin m → ℝ) :
    let J := paperNormalizedBracketCLMDot (paperBasisAdOperatorDot b)
    J (J x y) = J x * J y - J y * J x := by
  dsimp only
  apply ContinuousLinearMap.ext
  intro z
  change paperNormalizedBracketCLMDot (paperBasisAdOperatorDot b)
      (paperNormalizedBracketCLMDot (paperBasisAdOperatorDot b) x y) z =
    paperNormalizedBracketCLMDot (paperBasisAdOperatorDot b) x
      (paperNormalizedBracketCLMDot (paperBasisAdOperatorDot b) y z) -
    paperNormalizedBracketCLMDot (paperBasisAdOperatorDot b) y
      (paperNormalizedBracketCLMDot (paperBasisAdOperatorDot b) x z)
  simp only [paperActualNormalizedBracket_basis_eq_dot,LinearEquiv.symm_apply_apply,lie_lie,map_sub]

/-- Exact bidegree scaling of each original pure word in the actual
generated coordinates. The fixed linear retraction is used only on
genuine generated vectors (the original first/second words).
The statement is valid at zero scale as well. -/
theorem paperNormalizedPureWord_coordinate_scaling_dot {E : Type*} {m : ℕ}
    [LieRing E] [LieAlgebra ℝ E] (X Y : ℕ → E)
    (b : Module.Basis (Fin m) ℝ (paperGeneratedPureLieDot X Y))
    (q : E →ₗ[ℝ] paperGeneratedPureLieDot X Y)
    (hq : ∀ z : paperGeneratedPureLieDot X Y, q (z:E) = z)
    (δ η : ℝ) (w : PureBigradedBracketWordDot) :
    pureWordEvalDot (forgetContinuousBracketDot
      (paperNormalizedBracketCLMDot (paperBasisAdOperatorDot b)))
      (fun n => b.equivFun (q (δ^n • X n))) (fun n => b.equivFun (q (η^n • Y n))) w =
        b.equivFun ((δ^(pureWordDegreeDot w).1 * η^(pureWordDegreeDot w).2) •
          paperGeneratedPureWordDot X Y w) := by
  let J := paperNormalizedBracketCLMDot (paperBasisAdOperatorDot b)
  let U := fun n => b.equivFun (q (δ^n • X n))
  let V := fun n => b.equivFun (q (η^n • Y n))
  change pureWordEvalDot (forgetContinuousBracketDot J) U V w = _
  induction w with
  | first n =>
    change b.equivFun (q (δ^(n+1) • X (n+1))) =
      b.equivFun ((δ^(n+1)*η^0) • paperGeneratedPureWordDot X Y (.first n))
    have h : (paperGeneratedPureWordDot X Y (.first n):E) = X (n+1) := rfl
    rw [pow_zero,mul_one,map_smul,←h,hq]
  | second n =>
    change b.equivFun (q (η^(n+1) • Y (n+1))) =
      b.equivFun ((δ^0*η^(n+1)) • paperGeneratedPureWordDot X Y (.second n))
    have h : (paperGeneratedPureWordDot X Y (.second n):E) = Y (n+1) := rfl
    rw [pow_zero,one_mul,map_smul,←h,hq]
  | bracket l r ihl ihr =>
    change J (pureWordEvalDot (forgetContinuousBracketDot J) U V l)
      (pureWordEvalDot (forgetContinuousBracketDot J) U V r) =
        b.equivFun ((δ^((pureWordDegreeDot l).1+(pureWordDegreeDot r).1) *
          η^((pureWordDegreeDot l).2+(pureWordDegreeDot r).2)) •
            paperGeneratedPureWordDot X Y (.bracket l r))
    rw [ihl,ihr]
    change paperNormalizedBracketCLMDot (paperBasisAdOperatorDot b) _ _ = _
    rw [paperActualNormalizedBracket_basis_eq_dot,LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply,paperGeneratedPureWord_bracket_dot,smul_lie,lie_smul,smul_smul]
    have hw :
        (δ^(pureWordDegreeDot l).1*η^(pureWordDegreeDot l).2) *
          (δ^(pureWordDegreeDot r).1*η^(pureWordDegreeDot r).2) =
        δ^((pureWordDegreeDot l).1+(pureWordDegreeDot r).1) *
          η^((pureWordDegreeDot l).2+(pureWordDegreeDot r).2) := by
      rw [pow_add,pow_add]
      ac_rfl
    rw [hw]

/-- Every actual selected maximal-frame original word evaluates to
its precise coordinate unit vector after scaling and transport through
that very frame. The selected word may vary with both positive scales. -/
theorem paperAdmissibleFrame_selected_pureWord_coordinate_dot {E : Type*} {m : ℕ}
    [LieRing E] [LieAlgebra ℝ E] (X Y : ℕ → E)
    (b : Module.Basis (Fin m) ℝ (paperGeneratedPureLieDot X Y))
    (q : E →ₗ[ℝ] paperGeneratedPureLieDot X Y)
    (hq : ∀ z : paperGeneratedPureLieDot X Y, q (z:E) = z)
    (S : Finset PureBigradedBracketWordDot) {ρ C : ℝ}
    (F : PaperAdmissibleScaledFrameDot b (fun k : S => paperGeneratedPureWordDot X Y k.1)
      (fun k : S => pureWordDegreeDot k.1) ρ C) (j : Fin m) :
    let bF := paperAdmissibleFrameBasisDot b (fun k : S => paperGeneratedPureWordDot X Y k.1)
      (fun k : S => pureWordDegreeDot k.1) F
    pureWordEvalDot (forgetContinuousBracketDot
        (paperNormalizedBracketCLMDot (paperBasisAdOperatorDot bF)))
      (fun n => bF.equivFun (q (F.δ^n • X n)))
      (fun n => bF.equivFun (q (F.η^n • Y n))) (F.pick j).1 =
        (Pi.single j (1:ℝ) : Fin m → ℝ) := by
  dsimp only
  let v := fun k : S => paperGeneratedPureWordDot X Y k.1
  let deg := fun k : S => pureWordDegreeDot k.1
  let bF := paperAdmissibleFrameBasisDot b v deg F
  change pureWordEvalDot (forgetContinuousBracketDot
      (paperNormalizedBracketCLMDot (paperBasisAdOperatorDot bF)))
    (fun n => bF.equivFun (q (F.δ^n • X n)))
    (fun n => bF.equivFun (q (F.η^n • Y n))) (F.pick j).1 = _
  rw [paperNormalizedPureWord_coordinate_scaling_dot X Y bF q hq]
  change bF.equivFun (gradedScaledWordDot v deg F.δ F.η (F.pick j)) = _
  have hBasis : bF j = gradedScaledWordDot v deg F.δ F.η (F.pick j) :=
    paperFrameBasis_apply_dot b (gradedScaledWordDot v deg F.δ F.η) F.pick F.nonsing j
  rw [←hBasis]
  funext i
  rw [Module.Basis.equivFun_self]
  by_cases hij : j = i
  · subst i
    simp
  · simp [hij,Ne.symm hij]

#print axioms paperActualNormalizedBracket_basis_eq_dot
#print axioms paperActualNormalizedBracket_commutator_dot
#print axioms paperNormalizedPureWord_coordinate_scaling_dot
#print axioms paperAdmissibleFrame_selected_pureWord_coordinate_dot

end Wigner.SupplementPV.AnalyticWordControlDot
