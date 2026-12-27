module
public import OpposingTubeNormalized
public import HermitianCut
public import ShearVacuumTranspose

@[expose] public section
noncomputable section
namespace Flandrin.OpposingGlobal

open MeasureTheory Complex InverseCutoff Filter Wigner.Opposing.Tube
open scoped ComplexInnerProductSpace ComplexConjugate Real
variable {d : ℕ} {ε σ : ℝ}

/-- Simultaneous reflection acts by the operator adjoint. -/
def tubeAdjoint (d : ℕ) : PhysOp d →ₗᵢ[ℝ] PhysOp d where
  toFun A := A.adjoint
  map_add' := fun A B => map_add ContinuousLinearMap.adjoint A B
  map_smul' := by
    intro c A
    change (c • A).adjoint = c • A.adjoint
    rw [← smul_one_smul ℂ c A,← smul_one_smul ℂ c A.adjoint,map_smulₛₗ]
    simp [Complex.real_smul]
  norm_map' := fun A => ContinuousLinearMap.adjoint.norm_map A

/-- Reflection of the second frequency acts by the complex-linear
transpose with respect to ordinary complex conjugation of waves. -/
def tubeTranspose (d : ℕ) : PhysOp d →ₗᵢ[ℂ] PhysOp d :=
  Swap.reversal (LinearIsometryEquiv.refl ℂ (PhysicalH d))

theorem shear_adjoint (hσ : 0 < σ) (p : ℝ × ℝ) :
    (globalShearFamily d ε hσ p).adjoint = globalShearFamily d ε hσ (-p) := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm]
  unfold globalShearFamily
  rw [dampedShearOperator_pair,dampedShearOperator_pair,← integral_conj]
  apply integral_congr_ae
  filter_upwards with z
  rw [map_mul,wigner_conj_swap]
  congr 1
  unfold dampedShearSymbol
  rw [← Complex.exp_conj]
  congr 1
  simp only [Prod.fst_neg,Prod.snd_neg,map_neg,map_add,map_sub,map_mul,
    Complex.ofReal_neg,Complex.conj_ofReal,Complex.conj_I]
  ring

theorem shear_transpose (hσ : 0 < σ) (p : ℝ × ℝ) :
    tubeTranspose d (globalShearFamily d ε hσ p) =
      globalShearFamily d ε hσ (p.1,-p.2) := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  change ⟪g,Swap.reverse (LinearIsometryEquiv.refl ℂ (PhysicalH d))
    (globalShearFamily d ε hσ p) f⟫ = _
  rw [Swap.reverse_pair,globalShearFamily,globalShearFamily,dampedShearOperator_pair,dampedShearOperator_pair]
  rw [← (Swap.flip_preserving d).integral_comp (Swap.flip d).measurableEmbedding
    (fun z => dampedShearSymbol (paperB ε) σ p.1 (-p.2) z * wignerPhase f g z)]
  apply integral_congr_ae
  filter_upwards with z
  have hS : shearS (paperB ε) (Swap.flip d z) = shearS (paperB ε) z := by
    apply Finset.sum_congr rfl
    intro i _
    simp [Swap.flip]
  have hT : shearT (Swap.flip d z) = -shearT z := by
    unfold shearT
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [Swap.flip]
  have hsymbol : dampedShearSymbol (paperB ε) σ p.1 (-p.2) (Swap.flip d z) =
      dampedShearSymbol (paperB ε) σ p.1 p.2 z := by
    rw [dampedShearSymbol,dampedShearSymbol,hS,hT]
    simp
  rw [hsymbol]
  exact congrArg (fun a => dampedShearSymbol (paperB ε) σ p.1 p.2 z * a)
    (Swap.conj_wigner f g (qCoord z) (pCoord z))

theorem tubeWeight_conj (hσ : 0 < σ) (p : ℝ × ℝ) (R : ℝ) (j : ℕ) :
    conj (tubeWeight ε σ p.1 p.2 R j) = tubeWeight ε σ (-p.1) (-p.2) R j := by
  have hfreq : conj (frequency σ p.1) = frequency σ (-p.1) := by
    simp [frequency]
  have hd : conj (delta (shearB ε) (frequency σ p.1) p.2) =
      delta (shearB ε) (frequency σ (-p.1)) (-p.2) := by
    simp [delta,hfreq,map_ofNat]
  have hden : conj (denominator ε (frequency σ p.1) p.2) =
      denominator ε (frequency σ (-p.1)) (-p.2) := by
    simp [denominator,hfreq]
  have hpow := Complex.conj_cpow (delta (shearB ε) (frequency σ p.1) p.2) ((j:ℂ)/2)
    (Complex.slitPlane_arg_ne_pi (globalDelta_slit hσ p))
  rw [hd,map_div₀,map_natCast,map_ofNat] at hpow
  unfold tubeWeight
  rw [map_div₀,map_mul,map_mul,Complex.conj_ofReal,← Complex.exp_conj,map_mul,
      hfreq,Complex.conj_ofReal,← hpow,map_mul,Complex.conj_ofReal,hden]

theorem tubeAction_adjoint (hσ : 0 < σ) (R : ℝ) (j : ℕ) (χ : ℝ → ℝ) (p : ℝ × ℝ) :
    tubeWeightedAction (globalShearFamily d ε hσ) ε σ R j χ (-p) =
      tubeAdjoint d (tubeWeightedAction (globalShearFamily d ε hσ) ε σ R j χ p) := by
  have hc : tubeCoordinate ε (-p) = tubeCoordinate ε p := by
    simp [tubeCoordinate,Wigner.Opposing.Tube.center]
  change _ = (tubeWeightedAction (globalShearFamily d ε hσ) ε σ R j χ p).adjoint
  rw [tubeWeightedAction,tubeWeightedAction,map_smulₛₗ,map_smulₛₗ,shear_adjoint,hc]
  simp only [Prod.fst_neg,Prod.snd_neg,Complex.conj_ofReal,tubeWeight_conj hσ]

theorem tubeAction_transpose (hσ : 0 < σ) (R : ℝ) (j : ℕ) (χ : ℝ → ℝ) (p : ℝ × ℝ) :
    tubeWeightedAction (globalShearFamily d ε hσ) ε σ R j χ (p.1,-p.2) =
      tubeTranspose d (tubeWeightedAction (globalShearFamily d ε hσ) ε σ R j χ p) := by
  have hc : tubeCoordinate ε (p.1,-p.2) = tubeCoordinate ε p := by simp [tubeCoordinate]
  have hw : tubeWeight ε σ p.1 (-p.2) R j = tubeWeight ε σ p.1 p.2 R j := by
    simp [tubeWeight,delta,denominator]
  simp only [tubeWeightedAction,hc,hw,map_smul,shear_transpose]

#print axioms tubeAction_adjoint
#print axioms tubeAction_transpose
end Flandrin.OpposingGlobal

