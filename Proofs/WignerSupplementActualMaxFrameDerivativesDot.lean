module
public import WignerSupplementActualUniformNormalizedDerivativesDot
public import WignerPaperISteinStreetGradedCoordinateTailDot
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! Uniform real analytic mixed derivatives in the actual
maximum-determinant frame of a finite pure-word family. The
algebraic Lie space is separate from the normed ambient space;
a fixed linear coordinate retraction avoids any second normed
Lie-algebra module instance. Frames may depend arbitrarily on
both scales. Invalid frame choices are set to zero only in the
internal uniform argument and are not used in the final bound. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open WignerPaperISteinStreet
open Module Set
open scoped Topology BigOperators

variable {E L I J : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [LieRing L] [LieAlgebra ℝ L] [Fintype I] [Fintype J] [DecidableEq J]

def paperActualFrameCLMDot (q : E →ₗ[ℝ] L) (b : Basis J ℝ L) (v : I → L)
    (d : I → ℕ×ℕ) (pick : J → I) (δ η : ℝ) : E →L[ℝ] (J → ℝ) :=
  ((gradedFrameCoordDot b (gradedScaledWordDot v d δ η) pick).comp q).toContinuousLinearMap

@[simp] theorem paperActualFrameCLM_apply_dot
    {E L I J : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [LieRing L] [LieAlgebra ℝ L] [Fintype I] [Fintype J] [DecidableEq J] (q : E →ₗ[ℝ] L) (b : Basis J ℝ L) (v : I → L)
    (d : I → ℕ×ℕ) (pick : J → I) (δ η : ℝ) (x : E) :
    paperActualFrameCLMDot q b v d pick δ η x =
      gradedFrameCoordDot b (gradedScaledWordDot v d δ η) pick (q x) := rfl

def paperGuardedFrameCLMDot (q : E →ₗ[ℝ] L) (b : Basis J ℝ L) (v : I → L)
    (d : I → ℕ×ℕ) (pick : J → I) (δ η : ℝ) : E →L[ℝ] (J → ℝ) := by
  classical
  exact if gradedIsMaxFrameDot b (gradedScaledWordDot v d δ η) pick ∧
        (gradedFrameMatrixDot b (gradedScaledWordDot v d δ η) pick).det ≠ 0
    then paperActualFrameCLMDot q b v d pick δ η else 0

theorem paperGuardedFrameCLM_of_valid_dot
    {E L I J : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [LieRing L] [LieAlgebra ℝ L] [Fintype I] [Fintype J] [DecidableEq J] (q : E →ₗ[ℝ] L) (b : Basis J ℝ L) (v : I → L)
    (d : I → ℕ×ℕ) (pick : J → I) (δ η : ℝ)
    (hm : gradedIsMaxFrameDot b (gradedScaledWordDot v d δ η) pick)
    (hn : (gradedFrameMatrixDot b (gradedScaledWordDot v d δ η) pick).det ≠ 0) :
    paperGuardedFrameCLMDot q b v d pick δ η = paperActualFrameCLMDot q b v d pick δ η := by
  classical
  rw [paperGuardedFrameCLMDot, ite_eq_left (And.intro hm hn)]

/-- Apply the exact degree-restricted normalized coordinate tail
to genuine original ambient Taylor coefficients. Their reference
coordinate norm is bounded by a fixed finite-dimensional linear
map's operator norm, not a scale-dependent frame norm. -/
theorem paperGuardedFrameTaylor_coordinateTail_dot
    {E L I J : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [LieRing L] [LieAlgebra ℝ L] [Fintype I] [Fintype J] [DecidableEq J]
    (f : ℝ → ℝ → E) (q : E →ₗ[ℝ] L) (b : Basis J ℝ L) (v : I → L) (d : I → ℕ×ℕ)
    (C K : ℝ) (hC : 0 ≤ C) (hK : 1 ≤ K) (D₁ D₂ : ℕ)
    (hD : ∀ k : I, (d k).1 ≤ D₁ ∧ (d k).2 ≤ D₂)
    (hgeom : ∀ i j : ℕ, ‖ordinaryBivariateTaylorCoeffDot f i j‖ ≤ C*K^(i+j))
    (hW : ∀ i j : ℕ, q (ordinaryBivariateTaylorCoeffDot f i j) ∈ weightedDownspanDot ℝ v d i j)
    (hTail : gradedUniformFrameTailBoundDot b v d) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ pick : J → I, ∀ δ η : ℝ, δ ∈ Ioc 0 1 → η ∈ Ioc 0 1 →
      ∀ i j : ℕ,
        ‖paperScaledTaylorCoordinateDot f (paperGuardedFrameCLMDot q b v d) pick δ η (i,j)‖ ≤
          C'*K^(i+j)*δ^(i-D₁)*η^(j-D₂) := by
  classical
  obtain ⟨B,hB,hbound⟩ := hTail
  let A : E →L[ℝ] (J → ℝ) := ((gradedBasisCoordDot b).comp q).toContinuousLinearMap
  let C' := B*‖A‖*C
  have hC' : 0 ≤ C' := by dsimp [C']; positivity
  refine ⟨C',hC',?_⟩
  intro pick δ η hδ hη i j
  let w := gradedScaledWordDot v d δ η
  let W := ordinaryBivariateTaylorCoeffDot f i j
  have hW' : q W ∈ weightedDownspanDot ℝ v d i j := hW i j
  have hRef : ‖gradedBasisCoordDot b (q W)‖ ≤ ‖A‖*(C*K^(i+j)) :=
    (A.le_opNorm W).trans (mul_le_mul_of_nonneg_left (hgeom i j) (norm_nonneg _))
  have hd : 0 < δ := hδ.1
  have he : 0 < η := hη.1
  have hR : 0 ≤ C'*K^(i+j)*δ^(i-D₁)*η^(j-D₂) := by positivity
  by_cases h : gradedIsMaxFrameDot b w pick ∧ (gradedFrameMatrixDot b w pick).det ≠ 0
  · rw [paperScaledTaylorCoordinateDot,paperGuardedFrameCLM_of_valid_dot q b v d pick δ η h.1 h.2,
      paperActualFrameCLM_apply_dot,map_smul]
    apply (pi_norm_le_iff_of_nonneg hR).mpr
    intro l
    rw [Real.norm_eq_abs]
    have hc := hbound D₁ D₂ hD δ η hδ hη i j (q W) hW' pick h.1 h.2 l
    calc
      _ ≤ B*‖gradedBasisCoordDot b (q W)‖*δ^(i-D₁)*η^(j-D₂) := hc
      _ ≤ B*(‖A‖*(C*K^(i+j)))*δ^(i-D₁)*η^(j-D₂) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hRef hB) (by positivity)) (by positivity)
      _ = _ := by dsimp [C']; ring
  · have hzero : paperGuardedFrameCLMDot q b v d pick δ η = 0 := by
      simp only [paperGuardedFrameCLMDot,ite_eq_right (show ¬
        (gradedIsMaxFrameDot b (gradedScaledWordDot v d δ η) pick ∧
          (gradedFrameMatrixDot b (gradedScaledWordDot v d δ η) pick).det ≠ 0) from h)]
    rw [paperScaledTaylorCoordinateDot, hzero]
    change ‖(0 : J → ℝ)‖ ≤ _
    rw [norm_zero]
    exact hR

/-- Genuine uniform derivative bound in every admissible actual
maximum frame, of the original analytic body after both scale
dilations and the fixed coordinate retraction. No norm of a
maximum-frame inverse is assumed to be uniformly bounded. -/
theorem paperActualMaxFrameMixedDerivative_uniform_dot
    (f : ℝ → ℝ → E) (q : E →ₗ[ℝ] L) (b : Basis J ℝ L) (v : I → L) (d : I → ℕ×ℕ)
    (r C K T : ℝ) (hr : 0 < r) (hC : 0 ≤ C) (hK : 1 ≤ K) (hT : 1 ≤ T)
    (D₁ D₂ : ℕ) (hD : ∀ k : I, (d k).1 ≤ D₁ ∧ (d k).2 ≤ D₂)
    (hf : ∀ x y : ℝ, |x| ≤ r → |y| ≤ r →
      HasSum (fun k : ℕ×ℕ => (x^k.1*y^k.2) • ordinaryBivariateTaylorCoeffDot f k.1 k.2) (f x y))
    (hgeom : ∀ i j : ℕ, ‖ordinaryBivariateTaylorCoeffDot f i j‖ ≤ C*K^(i+j))
    (hW : ∀ i j : ℕ, q (ordinaryBivariateTaylorCoeffDot f i j) ∈ weightedDownspanDot ℝ v d i j)
    (hTail : gradedUniformFrameTailBoundDot b v d) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ p s : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ pick : J → I, ∀ δ η : ℝ, 0 < δ → δ ≤ ρ → 0 < η → η ≤ ρ →
        gradedIsMaxFrameDot b (gradedScaledWordDot v d δ η) pick →
        (gradedFrameMatrixDot b (gradedScaledWordDot v d δ η) pick).det ≠ 0 →
        ∀ x y : ℝ, x ∈ Ioo (-T) T → y ∈ Ioo (-T) T →
          ‖iteratedDeriv s (fun t => iteratedDeriv p (fun z =>
            gradedFrameCoordDot b (gradedScaledWordDot v d δ η) pick (q (f (δ*z) (η*t)))) x) y‖ ≤ M := by
  obtain ⟨C',hC',hcoef⟩ := paperGuardedFrameTaylor_coordinateTail_dot f q b v d C K hC hK
    D₁ D₂ hD hgeom hW hTail
  obtain ⟨ρ,hρ,hρ₁,hbound⟩ := paperScaledActualMixedDerivative_uniform_dot f
    (paperGuardedFrameCLMDot q b v d) r C' K T hr hC' hK hT D₁ D₂ hf hcoef
  refine ⟨ρ,hρ,hρ₁,?_⟩
  intro p s
  obtain ⟨M,hM,h⟩ := hbound p s
  refine ⟨M,hM,?_⟩
  intro pick δ η hδ hdρ hη heρ hm hn x y hx hy
  simpa only [paperGuardedFrameCLM_of_valid_dot q b v d pick δ η hm hn,paperActualFrameCLM_apply_dot]
    using h pick δ η hδ hdρ hη heρ x y hx hy

#print axioms paperActualFrameCLM_apply_dot
#print axioms paperGuardedFrameCLM_of_valid_dot
#print axioms paperGuardedFrameTaylor_coordinateTail_dot
#print axioms paperActualMaxFrameMixedDerivative_uniform_dot
end Wigner.SupplementPV.AnalyticWordControlDot
