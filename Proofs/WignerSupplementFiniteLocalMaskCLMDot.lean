module
public import LocalMaskTransfer

@[expose] public section

/-! Finite local masks define genuine bounded complex-linear
operators. The construction uses the actual normalized author
mask measure and kernel, with no assumption of a singular integral
bound or any choice of coordinates for the physical Hilbert space. -/

noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV MeasureTheory Set
open scoped ComplexInnerProductSpace

variable {d : ℕ} {P : ℝ} {U : LocalFamily d}
  {s : Finset MaskIndex} {ψ χ : MaskIndex → ℝ → ℂ}

def finiteLocalMaskVectorDot {d : ℕ} (U : LocalFamily d)
    (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ)
    (a b r : ℝ) (v : PhysicalH d) : PhysicalH d :=
  representationIntegralDot (maskMeasure s) (fun p : ℝ × ℝ => U p.1 p.2)
    (maskMap s id r) (maskKernel s ψ χ a b r) v

theorem finiteLocalMaskVector_integrable_dot
    (hU : ∀ v, Continuous (fun p : ℝ × ℝ => U p.1 p.2 v))
    (hψ : ∀ p ∈ s, LocalBump (ψ p) P)
    (hχ : ∀ p ∈ s, LocalBump (χ p) P)
    (a b r : ℝ) (v : PhysicalH d) :
    Integrable (fun z : MaskPoint s => maskKernel s ψ χ a b r z •
      U (maskArgs r z.1 z.2).1 (maskArgs r z.1 z.2).2 v) (maskMeasure s) := by
  exact orbit_integrable (fun p : ℝ × ℝ => U p.1 p.2) hU
    (maskMap_measurable s measurable_id r) (maskKernel_integrable hψ hχ a b r) v

theorem finiteLocalMaskVector_eq_integral_dot (a b r : ℝ) (v : PhysicalH d) :
    finiteLocalMaskVectorDot U s ψ χ a b r v =
      ∫ z : MaskPoint s, maskKernel s ψ χ a b r z •
        U (maskArgs r z.1 z.2).1 (maskArgs r z.1 z.2).2 v ∂maskMeasure s := rfl

theorem finiteLocalMaskVector_add_dot
    (hU : ∀ v, Continuous (fun p : ℝ × ℝ => U p.1 p.2 v))
    (hψ : ∀ p ∈ s, LocalBump (ψ p) P)
    (hχ : ∀ p ∈ s, LocalBump (χ p) P)
    (a b r : ℝ) (u v : PhysicalH d) :
    finiteLocalMaskVectorDot U s ψ χ a b r (u+v) =
      finiteLocalMaskVectorDot U s ψ χ a b r u +
      finiteLocalMaskVectorDot U s ψ χ a b r v := by
  simp only [finiteLocalMaskVector_eq_integral_dot, map_add, smul_add]
  exact integral_add (finiteLocalMaskVector_integrable_dot hU hψ hχ a b r u)
    (finiteLocalMaskVector_integrable_dot hU hψ hχ a b r v)

theorem finiteLocalMaskVector_smul_dot
    (a b r : ℝ) (c : ℂ) (v : PhysicalH d) :
    finiteLocalMaskVectorDot U s ψ χ a b r (c • v) =
      c • finiteLocalMaskVectorDot U s ψ χ a b r v := by
  simp only [finiteLocalMaskVector_eq_integral_dot, map_smul]
  rw [← integral_smul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => smul_comm _ _ _

def finiteLocalMaskCostDot (s : Finset MaskIndex)
    (ψ χ : MaskIndex → ℝ → ℂ) (a b r : ℝ) : ℝ :=
  ∫ z : MaskPoint s, ‖maskKernel s ψ χ a b r z‖ ∂maskMeasure s

theorem finiteLocalMaskCost_nonneg_dot (a b r : ℝ) :
    0 ≤ finiteLocalMaskCostDot s ψ χ a b r :=
  integral_nonneg (fun _ => norm_nonneg _)

theorem finiteLocalMaskVector_norm_dot (a b r : ℝ) (v : PhysicalH d) :
    ‖finiteLocalMaskVectorDot U s ψ χ a b r v‖ ≤
      finiteLocalMaskCostDot s ψ χ a b r * ‖v‖ := by
  rw [finiteLocalMaskVector_eq_integral_dot, finiteLocalMaskCostDot,
    ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1
  funext z
  rw [norm_smul, LinearIsometryEquiv.norm_map]

def finiteLocalMaskCLMDot {d : ℕ} (U : LocalFamily d)
    (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ) (P a b r : ℝ)
    (hU : ∀ v, Continuous (fun p : ℝ × ℝ => U p.1 p.2 v))
    (hψ : ∀ p ∈ s, LocalBump (ψ p) P)
    (hχ : ∀ p ∈ s, LocalBump (χ p) P) :
    PhysicalH d →L[ℂ] PhysicalH d :=
  (show PhysicalH d →ₗ[ℂ] PhysicalH d from
      { toFun := finiteLocalMaskVectorDot U s ψ χ a b r
        map_add' := finiteLocalMaskVector_add_dot hU hψ hχ a b r
        map_smul' := finiteLocalMaskVector_smul_dot a b r }).mkContinuous
    (finiteLocalMaskCostDot s ψ χ a b r) (finiteLocalMaskVector_norm_dot a b r)

theorem finiteLocalMaskCLM_apply_dot
    (hU : ∀ v, Continuous (fun p : ℝ × ℝ => U p.1 p.2 v))
    (hψ : ∀ p ∈ s, LocalBump (ψ p) P)
    (hχ : ∀ p ∈ s, LocalBump (χ p) P)
    (a b r : ℝ) (v : PhysicalH d) :
    finiteLocalMaskCLMDot U s ψ χ P a b r hU hψ hχ v =
      finiteLocalMaskVectorDot U s ψ χ a b r v := rfl

/-- Exactly the author's finite sum of normalized band pieces, not
a new mask representation. -/
theorem finiteLocalMaskCLM_bandPiece_dot
    (hU : ∀ v, Continuous (fun p : ℝ × ℝ => U p.1 p.2 v))
    (hψ : ∀ p ∈ s, LocalBump (ψ p) P)
    (hχ : ∀ p ∈ s, LocalBump (χ p) P)
    (a b r : ℝ) (v : PhysicalH d) :
    finiteLocalMaskCLMDot U s ψ χ P a b r hU hψ hχ v =
      ∑ p ∈ s, bandPiece U v ψ χ a b r p := by
  rw [finiteLocalMaskCLM_apply_dot, finiteLocalMaskVectorDot]
  exact
    (mask_integral (fun p : ℝ × ℝ => U p.1 p.2)
      measurable_id hU hψ hχ a b r v)

theorem finiteLocalMaskCLM_coeff_dot
    (hU : ∀ v, Continuous (fun p : ℝ × ℝ => U p.1 p.2 v))
    (hψ : ∀ p ∈ s, LocalBump (ψ p) P)
    (hχ : ∀ p ∈ s, LocalBump (χ p) P)
    (a b r : ℝ) (v u : PhysicalH d) :
    ⟪v,finiteLocalMaskCLMDot U s ψ χ P a b r hU hψ hχ u⟫ =
      ∫ z : MaskPoint s, maskKernel s ψ χ a b r z *
        ⟪v,U (maskArgs r z.1 z.2).1 (maskArgs r z.1 z.2).2 u⟫
        ∂maskMeasure s := by
  rw [finiteLocalMaskCLM_apply_dot, finiteLocalMaskVector_eq_integral_dot]
  change (innerSL ℂ v) (∫ z : MaskPoint s, maskKernel s ψ χ a b r z •
      U (maskArgs r z.1 z.2).1 (maskArgs r z.1 z.2).2 u ∂maskMeasure s) = _
  rw [← (innerSL ℂ v).integral_comp_comm
    (finiteLocalMaskVector_integrable_dot hU hψ hχ a b r u)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by simp only [innerSL_apply_apply, inner_smul_right]

#print axioms finiteLocalMaskVector_integrable_dot
#print axioms finiteLocalMaskVector_add_dot
#print axioms finiteLocalMaskVector_smul_dot
#print axioms finiteLocalMaskVector_norm_dot
#print axioms finiteLocalMaskCLM_bandPiece_dot
#print axioms finiteLocalMaskCLM_coeff_dot
end Flandrin.Graph
