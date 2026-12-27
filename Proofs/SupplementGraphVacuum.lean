module
public import SupplementGraphDual

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix
variable {S : Mat d} {U : Lift d}

theorem Covers.displace_map {M : Mat d} (h : Covers U M) (s : Phase d) (v : PhysicalH d) :
    displace s (U v) = U (displace (M *ᵥ s) v) := by
  change refl s (refl 0 (U v)) = U (refl _ (refl 0 v))
  rw [h.refl_map,h.refl_map,Matrix.mulVec_zero]

def coherentElement (F : Params d → Params d → ℂ) (s t : Phase d) :=
  Complex.exp (-(lengthSq s:ℂ)) * Complex.exp (-(lengthSq t:ℂ)) *
    F (param s) (param t)

theorem matrixElement_coherent (U : Lift d) (s t : Phase d) :
    coherentElement (matrixElement U) s t = ⟪coherent t,U (coherent s)⟫ := by
  rw [coherent_packet,coherent_packet,map_smul,inner_smul_right,inner_smul_left,
    ←Complex.exp_conj,map_neg,conj_ofReal,coherentElement,mul_assoc]
  rfl

theorem matrixElement_graph (hS : S ∈ Matrix.symplecticGroup (Fin d) ℝ)
    (h : Covers U S⁻¹) (s : Phase d) :
    coherentElement (matrixElement U) s (S *ᵥ s) = matrixElement U 0 0 := by
  rw [matrixElement_coherent,coherent,coherent]
  have he := h.displace_map (S *ᵥ s) (packetLp 0)
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (SymplecticGroup.symplectic_det hS),
    Matrix.one_mulVec] at he
  rw [←he,LinearIsometry.inner_map_map]
  rfl

theorem matrixElement_nonzero (hS : S ∈ Matrix.symplecticGroup (Fin d) ℝ)
    (h : Covers U S⁻¹) : matrixElement U 0 0 ≠ 0 := by
  intro ho
  have he : ∀ z w, matrixElement U z w = 0 := by
    apply diagram_eq (G := fun _ _ => 0) (matrixElement_entire U)
      (fun _ _ _ _ => differentiable_const _) hS
    intro s
    have hh := (matrixElement_graph hS h s).trans ho
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _))
  have hf : innerSL ℂ (U (packetLp 0)) = 0 := by
    apply ContinuousLinearMap.ext_on (packet_span_dense d)
    rintro _ ⟨z,rfl⟩
    have hh := congrArg conj (he 0 z)
    rw [matrixElement,inner_conj_symm,map_zero] at hh
    exact hh
  have hh := DFunLike.congr_fun hf (U (packetLp 0))
  change ⟪U (packetLp 0),U (packetLp 0)⟫ = 0 at hh
  rw [U.inner_map_map,packetLp_gram] at hh
  exact (mul_ne_zero (pow_ne_zero _ (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'))
    (Finset.prod_ne_zero_iff.mpr fun _ _ => exp_ne_zero _)) hh

#print axioms matrixElement_nonzero
end Flandrin.Graph
