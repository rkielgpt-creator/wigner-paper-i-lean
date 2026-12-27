module
public import DoubleLp
public import TwoWignerTransform
public import ShearClock
public import Forms

@[expose] public section
namespace Flandrin
open MeasureTheory Complex Finset Filter
noncomputable section
theorem doubleLp_phase {d:ℕ} (r:ℝ) (hr:0<r) (x:PhaseX d) :
 wignerPhase (doubleLp d r hr) (doubleLp d r hr) x=∏i,twoW (widthK r) (widthA r) (x i) := by
  let F:=doubleLp d r hr
  have he:(F:(Fin d→ℝ)→ℂ)=ᵐ[volume]tensorG d r := (tensorG_memLp d r hr).coeFn_toLp
  have hx:=wigner_hilbert (tensorG d r) (tensorG d r) F F he he (qCoord x) (pCoord x)
  rw [literalHilbert,←hx]
  unfold tensorG
  rw [wignerN_product]
  apply Finset.prod_congr rfl;intro i _
  simp only [twoW,Fin.sum_univ_two,widthK,widthA,Matrix.cons_val_zero,Matrix.cons_val_one,qCoord,pCoord]
  rfl
#print axioms doubleLp_phase
end
end Flandrin