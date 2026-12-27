module
public import ShellTurn
public import Forms
public import SympMeasure

@[expose] public section
namespace Flandrin
open MeasureTheory Complex Matrix Finset
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
def hopfTurn (d:ℕ): PhaseX d ≃ₗ[ℝ] PhaseX d:=
  sympP (Matrix.J (Fin d) ℝ) (SymplecticGroup.J_mem _ _)
theorem hopfTurn_pair {d:ℕ} (x:PhaseX d) (i:Fin d): hopfTurn d x i=(-(x i).2,(x i).1) := by
  unfold hopfTurn;rw [sympP_apply]
  simp only [Matrix.J,Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,Matrix.one_mulVec,Matrix.neg_mulVec,
    zero_add,add_zero,splitP,Sum.elim_comp_inl,Sum.elim_comp_inr];rfl
theorem hopfTurn_preserving (d:ℕ):MeasurePreserving (hopfTurn d) (phaseVolume d) (phaseVolume d):=sympP_preserving _ _
theorem shell_self_hopf {d k:ℕ} (v:(Fin d→ℕ)→ℂ) (x:PhaseX d):
 wignerPhase (hermiteSuperposition (degreeShell d k) v) (hermiteSuperposition (degreeShell d k) v) (hopfTurn d x)=
 wignerPhase (hermiteSuperposition (degreeShell d k) v) (hermiteSuperposition (degreeShell d k) v) x := by
  let F:=hermiteSuperposition (degreeShell d k) v
  let c:=I^k
  have H:=wigner_quarterTurn F F (-pCoord x) (qCoord x)
  rw [neg_neg] at H
  have hs:quarterTurn d F=c • F :=physical_shell_turn v
  rw [hs] at H
  have hq:qCoord (hopfTurn d x)= -pCoord x :=funext (fun i=>congrArg Prod.fst (hopfTurn_pair x i))
  have hp:pCoord (hopfTurn d x)=qCoord x :=funext (fun i=>congrArg Prod.snd (hopfTurn_pair x i))
  have H':wignerPhase (c • F) (c • F) (hopfTurn d x)=wignerPhase F F x := by
    simpa only [wignerPhase,hq,hp] using H
  have hc:c*conj c=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq];simp [c,norm_pow]
  rw [literalHilbert,map_smul,inner_smul_left,inner_smul_right] at H'
  change wignerPhase F F (hopfTurn d x)=wignerPhase F F x
  rw [literalHilbert F F (hopfTurn d x)]
  convert H' using 1
  rw [←one_mul (((Real.pi:ℂ)⁻¹)^d * _),←hc];ring
theorem hopf_odd_integral {d:ℕ} (f:PhaseX d→ℝ) (h:∀x,f (hopfTurn d x) = - f x):
 ∫x,f x ∂phaseVolume d=0 := by
  have he:MeasurableEmbedding (hopfTurn d) :=
    (hopfTurn d).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have H: (∫x,f (hopfTurn d x) ∂phaseVolume d)=∫x,f x ∂phaseVolume d:=
    (hopfTurn_preserving d).integral_comp he f
  simp_rw [h,integral_neg] at H;linarith
#print axioms shell_self_hopf
#print axioms hopf_odd_integral
end
end Flandrin