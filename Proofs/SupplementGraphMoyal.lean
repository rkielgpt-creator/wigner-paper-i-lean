module
public import SupplementGraphMass
public import MoyalIntegral

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix

theorem vacuum_ne (d : ℕ) : (packetLp (0 : Params d)) ≠ 0 := by
  intro he
  have hh := packetLp_gram (0 : Params d) 0
  rw [he,inner_zero_right] at hh
  exact (mul_ne_zero (pow_ne_zero _ (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'))
    (Finset.prod_ne_zero_iff.mpr fun _ _ => exp_ne_zero _)) hh.symm

theorem displace_coherent (s t : Phase d) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ displace s (coherent t) = c • coherent (t+s) := by
  let a := Complex.exp (-(lengthSq t:ℂ)) * Complex.exp (exponent (param t) (param s) 1)
  let b := Complex.exp (-(lengthSq (t+s):ℂ))
  have he : displace s (coherent t) = (a/b) • coherent (t+s) := by
    have hh := displace_packet s 1 (param t)
    rw [one_smul,trail] at hh
    have ha : affine (param t) (param s) 1 = param (t+s) := by
      rw [param_add]
      funext i
      simp [affine]
    rw [coherent_packet,map_smul,hh,ha,smul_smul,coherent_packet,smul_smul,
      div_mul_cancel₀ _ (show b ≠ 0 from exp_ne_zero _)]
  refine ⟨_,?_,he⟩
  have hn := congrArg norm he
  simp only [coherent,LinearIsometry.norm_map,norm_smul] at hn
  exact (mul_right_cancel₀ (norm_ne_zero_iff.mpr (vacuum_ne d))
    (hn.symm.trans (one_mul _).symm))

theorem opposite_norm {S : Mat d} {U : Lift d} (hs : S ∈ Matrix.symplecticGroup (Fin d) ℝ)
    (h : Covers U S⁻¹) (s : Phase d) :
    ‖coherentElement (matrixElement U) s (-s)‖ =
      ‖⟪coherent ((-(1+S)) *ᵥ s),U (packetLp 0)⟫‖ := by
  have he := h.displace_map (S *ᵥ s) (packetLp 0)
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (SymplecticGroup.symplectic_det hs),
    Matrix.one_mulVec] at he
  rw [matrixElement_coherent,show coherent s = displace s (packetLp 0) from rfl,←he]
  obtain ⟨c,hc,hco⟩ := displace_coherent (S *ᵥ s) ((-(1+S)) *ᵥ s)
  rw [←(displace (S *ᵥ s)).inner_map_map (coherent ((-(1+S)) *ᵥ s)),hco,inner_smul_left,norm_mul,
    Complex.norm_conj,hc,one_mul,Matrix.neg_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,
    neg_add,add_assoc,neg_add_cancel,add_zero]

#print axioms opposite_norm
end Flandrin.Graph
