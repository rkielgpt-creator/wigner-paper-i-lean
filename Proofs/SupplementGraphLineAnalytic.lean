module
public import SupplementGraphLineRepeat

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV Set InverseCutoff
open scoped Topology Matrix.Norms.Operator ENNReal Real

variable {d : ℕ}

open WignerPaperISteinStreet
namespace MatrixStreet

open scoped Flandrin.Graph.MatrixStreet Matrix

theorem singleMode_analytic (X : Mat 1) : AnalyticAt ℝ singleMode X := by
  let π₁ : Mat 1 →ₗ[ℝ] M := {
    toFun := singleMode
    map_add' := fun A B => by
      apply Function.LeftInverse.injective singleMode_repeat
      rw [repeat_singleMode,modeRepeat_add,repeat_singleMode,repeat_singleMode]
    map_smul' := fun c A => by
      change singleMode (c • A) = c • singleMode A
      apply Function.LeftInverse.injective singleMode_repeat
      rw [repeat_singleMode,modeRepeat_smul,repeat_singleMode] }
  exact π₁.toContinuousLinearMap.analyticAt X

variable {e : ℝ} {u : ℝ × ℝ} {y : ℝ}

theorem modeLift_analytic (hu : u ≠ 0)
    (hi : IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) u y).det) :
    AnalyticAt ℝ (Function.uncurry (modeLift e)) (u,y) :=
  (singleMode_analytic _).comp (stripCurve_analytic (shearAxis_positive 1 e) hu hi)

theorem modeLift_zero (e : ℝ) (hu : u ≠ 0) : modeLift e u 0 = 1 := by
  rw [modeLift,stripCurve_zero (shearAxis_positive _ _) _ hu,←modeRepeat_one 1,singleMode_repeat]

theorem modeLift_det (hu : u ≠ 0)
    (hi : IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) u y).det) :
    (modeLift e u y).det = 1 := by
  have hs : (shearAxis 1 (-e)).IsSymm := by
    simpa [Matrix.IsSymm] using (shearAxis_positive 1 (-e)).isHermitian.eq
  have hx := stripCurve_symplectic (shearAxis_positive _ _) hs hu hi
  let X := modeLift e u y
  have h : X * WignerPaperISteinStreet.J * Xᵀ = WignerPaperISteinStreet.J := by
    apply Function.LeftInverse.injective singleMode_repeat
    rw [modeRepeat_mul,modeRepeat_mul,modeRepeat_transpose,modeRepeat_J,paperJ_eq,
      Matrix.mul_neg,Matrix.neg_mul]
    unfold X
    rw [modeLift_repeat 1 e hu hi,SymplecticGroup.mem_iff.mp hx]
  have ht := congrArg (fun A : M => A 0 1) h
  simp [WignerPaperISteinStreet.J,Matrix.mul_apply,Fin.sum_univ_two] at ht
  change X.det = _
  rw [Matrix.det_fin_two]
  linarith

#print axioms modeLift_det
end MatrixStreet
end Flandrin.Graph
