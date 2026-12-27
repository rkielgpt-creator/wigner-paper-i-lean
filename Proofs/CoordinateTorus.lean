module
public import TorusExpMoment
public import HermiteCross
public import SympMeasure
public import SympBlock

@[expose] public section
namespace Flandrin
open Finset Complex Matrix MeasureTheory
open scoped Matrix ComplexConjugate
noncomputable section
def coordPhaseMatrix {d:ℕ} (θ:Fin d→TorusOne):Matrix (Fin d⊕Fin d) (Fin d⊕Fin d) ℝ:=
 let a:=Matrix.diagonal (fun i=>(phaseMon 1 (θ i)).re)
 let b:=Matrix.diagonal (fun i=>(phaseMon 1 (θ i)).im)
 Matrix.fromBlocks a (-b) b a
theorem coordPhase_symp {d:ℕ} (θ:Fin d→TorusOne):
 coordPhaseMatrix θ∈Matrix.symplecticGroup (Fin d) ℝ := by
  let a:=fun i=>(phaseMon 1 (θ i)).re
  let b:=fun i=>(phaseMon 1 (θ i)).im
  change Matrix.fromBlocks (diagonal a) (-diagonal b) (diagonal b) (diagonal a)∈_
  rw [SymplecticGroup.fromBlocks_mem_iff]
  have h(i): a i*a i+b i*b i=1 := by
    change Complex.normSq (phaseMon 1 (θ i))=1
    rw [Complex.normSq_eq_norm_sq,norm_phaseMon,one_pow]
  simp only [Matrix.IsSymm,Matrix.transpose_mul,Matrix.transpose_neg,Matrix.diagonal_transpose,Matrix.neg_mul,Matrix.mul_neg,
      Matrix.diagonal_mul_diagonal,sub_neg_eq_add,←Matrix.diagonal_add]
  constructor
  · congr 1;funext i;exact mul_comm _ _
  constructor
  · congr 2;funext i;exact mul_comm _ _
  · ext i j;by_cases hij:i=j
    · subst j;simp [h]
    · simp [Matrix.diagonal_apply,Matrix.one_apply,hij]
def coordPhase {d:ℕ} (θ:Fin d→TorusOne):PhaseX d≃ₗ[ℝ]PhaseX d:=
 sympP (coordPhaseMatrix θ) (coordPhase_symp θ)
theorem coordPhase_pair {d:ℕ} (θ:Fin d→TorusOne) (x:PhaseX d) (i:Fin d) :
 (coordPhase θ x) i=
 ((phaseMon 1 (θ i)).re*(x i).1-(phaseMon 1 (θ i)).im*(x i).2,
  (phaseMon 1 (θ i)).im*(x i).1+(phaseMon 1 (θ i)).re*(x i).2) := by
  unfold coordPhase;rw [sympP_apply]
  change ((coordPhaseMatrix θ *ᵥ splitP d x) (.inl i),(coordPhaseMatrix θ *ᵥ splitP d x) (.inr i))=_
  simp [coordPhaseMatrix,Matrix.fromBlocks_mulVec,Matrix.mulVec_diagonal,splitP,sub_eq_add_neg]
theorem coordPhase_parameter {d:ℕ} (θ:Fin d→TorusOne) (x:PhaseX d):
 classicalParam (qCoord (coordPhase θ x)) (pCoord (coordPhase θ x))=
 fun i=> classicalParam (qCoord x) (pCoord x) i*phaseMon 1 (θ i) := by
  funext i
  rw [show classicalParam (qCoord x) (pCoord x) i=Complex.mk (x i).1 (x i).2 by apply Complex.ext <;> simp [classicalParam,qCoord,pCoord]]
  apply Complex.ext <;> simp [classicalParam,qCoord,pCoord,coordPhase_pair,Complex.mul_re,Complex.mul_im] <;> ring
theorem coordPhase_preserving {d:ℕ} (θ:Fin d→TorusOne):
 MeasurePreserving (coordPhase θ) (phaseVolume d) (phaseVolume d):=sympP_preserving _ _
#print axioms coordPhase_preserving
#print axioms coordPhase_parameter
end
end Flandrin