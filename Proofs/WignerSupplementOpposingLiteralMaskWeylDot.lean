module
public import WignerSupplementLiteralGraphMaskWeylDot
public import ShearVacuumMask
public import SupplementGraphPhase

@[expose] public section

/-! The actual opposing quadratic forms in the normalized
frequency coordinates. The matrices are the literal tilted
Euclidean Gram matrices, with the factor 2π required by
the existing angularChange. This specializes the amplitude
connector to the author's exact undampedForm, not a new
quadratic symbol or a new frequency convention. -/

noncomputable section
namespace Flandrin.InverseCutoff
open Complex MeasureTheory Flandrin.Graph Flandrin.FixedCount Wigner.SupplementPV Matrix
open scoped Matrix SchwartzMap ComplexInnerProductSpace

def opposingGraphTiltDot (d : ℕ) (h : ℝ) : Mat d :=
  (2*Real.pi) • ((tiltMatrix d h)ᵀ * tiltMatrix d h)

def opposingGraphPlusDot (d : ℕ) (ε : ℝ) : Mat d :=
  opposingGraphTiltDot d (ε/2)

def opposingGraphMinusDot (d : ℕ) (ε : ℝ) : Mat d :=
  opposingGraphTiltDot d (-(ε/2))

theorem opposingGraphTilt_symm_dot (d : ℕ) (h : ℝ) :
    (opposingGraphTiltDot d h).IsSymm := by
  unfold opposingGraphTiltDot
  change ((2*Real.pi) • ((tiltMatrix d h)ᵀ*tiltMatrix d h))ᵀ = _
  rw [Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_transpose]

theorem opposingGraphTilt_split_dot {d : ℕ} (h : ℝ) (z : PhaseX d) :
    tiltMatrix d h *ᵥ splitP d z = splitP d (tiltPhase h z) := by
  have he := congrArg (splitP d) (tilt_phase_eq h z)
  rw [sympP_apply,LinearEquiv.apply_symm_apply] at he
  exact he

theorem opposingGraphTilt_qdot_dot {d : ℕ} (h : ℝ) (z : PhaseX d) :
    qdot (opposingGraphTiltDot d h) (splitP d z) (splitP d z) =
      (2*Real.pi)*quadraticWindow (fun _ => 1) (tiltPhase h z) := by
  change splitP d z ⬝ᵥ (((2*Real.pi) • ((tiltMatrix d h)ᵀ *
    tiltMatrix d h)) *ᵥ splitP d z) = _
  rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,opposingGraphTilt_split_dot]
  congr 1
  change lengthSq (splitP d (tiltPhase h z)) = _
  rw [length_sum]
  simp [splitP,quadraticWindow]

theorem opposingGraphPlus_qdot_dot {d : ℕ} (ε : ℝ) (z : PhaseX d) :
    qdot (opposingGraphPlusDot d ε) (splitP d z) (splitP d z) =
      (2*Real.pi)*paperQPlus ε z := by
  rw [opposingGraphPlusDot,opposingGraphTilt_qdot_dot,paperQPlus_tilt]

theorem opposingGraphMinus_qdot_dot {d : ℕ} (ε : ℝ) (z : PhaseX d) :
    qdot (opposingGraphMinusDot d ε) (splitP d z) (splitP d z) =
      (2*Real.pi)*paperQMinus ε z := by
  rw [opposingGraphMinusDot,opposingGraphTilt_qdot_dot,paperQMinus_tilt]

theorem opposingGraph_qdot_dot {d : ℕ} (ε : ℝ) (p : ℝ × ℝ) (z : PhaseX d) :
    qdot (graphLocalQuadraticDot (opposingGraphPlusDot d ε)
      (opposingGraphMinusDot d ε) p) (splitP d z) (splitP d z) =
      (2*Real.pi)*(p.1*paperQPlus ε z+p.2*paperQMinus ε z) := by
  have hp := opposingGraphPlus_qdot_dot ε z
  have hq := opposingGraphMinus_qdot_dot ε z
  change (splitP d z ⬝ᵥ ((p.1 • opposingGraphPlusDot d ε +
    p.2 • opposingGraphMinusDot d ε) *ᵥ splitP d z)) = _
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,
    dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  change splitP d z ⬝ᵥ (opposingGraphPlusDot d ε *ᵥ splitP d z) = _ at hp
  change splitP d z ⬝ᵥ (opposingGraphMinusDot d ε *ᵥ splitP d z) = _ at hq
  rw [hp,hq]
  ring

theorem opposingGraph_symbol_eq_dot {d : ℕ} (ε : ℝ) (p : ℝ × ℝ)
    (z : PhaseX d) :
    totalSymbol (graphLocalQuadraticDot (opposingGraphPlusDot d ε)
      (opposingGraphMinusDot d ε) p) z =
      dampedShearSymbol (paperB ε) 0 (angularChange ε p).1 (angularChange ε p).2 z := by
  rw [totalSymbol,phaseFactor,opposingGraph_qdot_dot,angularChange_apply]
  unfold dampedShearSymbol paperQPlus paperQMinus
  congr 1
  push_cast
  ring

theorem opposingGraph_weyl_eq_dot {d : ℕ} (ε : ℝ) (p : ℝ × ℝ)
    (u v : PhysicalH d) :
    localGraphWeylCoefficientDot (opposingGraphPlusDot d ε)
      (opposingGraphMinusDot d ε) p u v = undampedForm ε p u v := by
  unfold localGraphWeylCoefficientDot undampedForm weightedForm
  simp_rw [opposingGraph_symbol_eq_dot]

def literalOpposingMaskWeylDot {d : ℕ} (ε : ℝ)
    (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ)
    (a b r : ℝ) (u v : PhysicalH d) : ℂ :=
  ∫ z : MaskPoint s, maskKernel s ψ χ a b r z *
    undampedForm ε (maskArgs r z.1 z.2) u v ∂maskMeasure s

theorem literalOpposingMaskWeyl_eq_dot {d : ℕ} (ε : ℝ)
    (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ)
    (a b r : ℝ) (u v : PhysicalH d) :
    literalOpposingMaskWeylDot ε s ψ χ a b r u v =
      literalLocalGraphMaskWeylDot (opposingGraphPlusDot d ε)
        (opposingGraphMinusDot d ε) s ψ χ a b r u v := by
  simp_rw [literalOpposingMaskWeylDot,literalLocalGraphMaskWeylDot,
    opposingGraph_weyl_eq_dot]

/-- Exact actual opposing undamped form. Uniformity in the mask,
scales and frequencies is preserved, with the sole analytic
input the normalized finite-mask operator bound. -/
theorem literalOpposingMaskWeyl_uniform_dot (d : ℕ) (ε : ℝ) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 ≤ C ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (U : LocalFamily d) (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ)
        (A B : ℝ), 0 ≤ B →
      ∀ (hU : ∀ v, Continuous (fun p : ℝ × ℝ => U p.1 p.2 v))
        (hψ : ∀ p ∈ s, LocalBump (ψ p) A)
        (hχ : ∀ p ∈ s, LocalBump (χ p) A),
      (∀ p : ℝ × ℝ, |p.1| ≤ 2*r → |p.2| ≤ 2*r →
        U p.1 p.2 = physical (graphLocalQuadraticDot
          (opposingGraphPlusDot d ε) (opposingGraphMinusDot d ε) p)) →
      (∀ a b : ℝ, ‖finiteLocalMaskCLMDot U s ψ χ A a b r hU hψ hχ‖ ≤ B) →
      ∀ (a b : ℝ) (v u : PhysicalH d), IsSchwartzWave u → IsSchwartzWave v →
        ‖literalOpposingMaskWeylDot ε s ψ χ a b r u v‖ ≤
          C*(B*‖v‖*‖u‖) := by
  simpa only [literalOpposingMaskWeyl_eq_dot] using
    (literalLocalGraphMaskWeyl_uniform_dot (opposingGraphPlusDot d ε)
      (opposingGraphMinusDot d ε) (opposingGraphTilt_symm_dot d (ε/2))
      (opposingGraphTilt_symm_dot d (-(ε/2))))

#print axioms opposingGraphTilt_symm_dot
#print axioms opposingGraphTilt_qdot_dot
#print axioms opposingGraphPlus_qdot_dot
#print axioms opposingGraphMinus_qdot_dot
#print axioms opposingGraph_qdot_dot
#print axioms opposingGraph_symbol_eq_dot
#print axioms opposingGraph_weyl_eq_dot
#print axioms literalOpposingMaskWeyl_uniform_dot
end Flandrin.InverseCutoff
