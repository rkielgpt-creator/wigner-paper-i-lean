module
public import ShearVacuumTranspose
@[expose] public section
noncomputable section
namespace Flandrin.OpposingGlobal.Swap
open Complex MeasureTheory InverseCutoff Graph Filter
open scoped ComplexInnerProductSpace ComplexConjugate Real
variable {d : ℕ}

open Wigner.Opposing.Tube

def transform (d : ℕ) (ε : ℝ) := reversal (turn d ε)

theorem transformed_pair (ε : ℝ) (f g : PhysicalH d) (z : PhaseX d) :
    wignerPhase (turn d ε (star g)) (turn d ε (star f)) z =
      wignerPhase f g (exchange d ε z) := by
  rw [rotation_lift]
  exact conj_wigner f g (qCoord (rotation d ε z)) (pCoord (rotation d ε z))

theorem transform_comp (ε : ℝ) (A B : PhysOp d) :
    transform d ε (A.comp B) = (transform d ε B).comp (transform d ε A) :=
  reverse_comp _ _ _

/-- Invariance under transposition after the scaled symplectic rotation,
including the actual damping. -/
theorem transform_shear (d : ℕ) (ε : ℝ) {σ : ℝ} (hσ : 0 < σ) (p : ℝ × ℝ) :
    transform d ε (globalShearFamily d ε hσ p) = globalShearFamily d ε hσ p := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  change ⟪g,reverse (turn d ε) (globalShearFamily d ε hσ p) f⟫ = _
  rw [reverse_pair,globalShearFamily,dampedShearOperator_pair,dampedShearOperator_pair]
  rw [← (exchange_preserving d ε).integral_comp (exchange_emb d ε)
    (fun z => dampedShearSymbol (paperB ε) σ p.1 p.2 z * wignerPhase f g z)]
  apply integral_congr_ae
  filter_upwards with z
  rw [transformed_pair,exchange_symbol]

def block (d : ℕ) (ε : ℝ) {σ : ℝ} (hσ : 0 < σ) (R : ℝ) (j : ℕ) (χ : ℝ → ℝ)
    (m : ℝ × ℝ → ℂ) : PhysOp d :=
  ∫ p : ℝ × ℝ, m p • tubeWeightedAction (globalShearFamily d ε hσ) ε σ R j χ p

/-- Any scalar subdivision of the weighted tube retains the symmetry.
In particular this applies to a whole frequency shell before imposing
position cutoffs in either argument. -/
theorem transform_block (d : ℕ) (ε : ℝ) {σ : ℝ} (hσ : 0 < σ) (R : ℝ) (j : ℕ)
    (χ : ℝ → ℝ) (m : ℝ × ℝ → ℂ) :
    transform d ε (block d ε hσ R j χ m) = block d ε hσ R j χ m := by
  unfold block
  rw [← LinearIsometry.integral_comp_comm]
  apply integral_congr_ae
  filter_upwards with p
  simp only [tubeWeightedAction,map_smul,transform_shear]

#print axioms transformed_pair
#print axioms transform_shear
#print axioms transform_block
end Flandrin.OpposingGlobal.Swap