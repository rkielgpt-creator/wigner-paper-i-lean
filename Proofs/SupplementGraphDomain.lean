module
public import SupplementGraphMatrix

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix Matrix.Norms.L2Operator

def graphBound (hd : 0 < d) (r : ℝ) := ‖(phi hd).toContinuousLinearMap‖ * r^2

theorem promote_norm (hd : 0 < d) (U : Lift d) (M : Mat d) {r : ℝ}
    (hr : ‖supplementEuclideanMatrixDot M‖ ≤ r) (v : FockH d) :
    ‖promote hd U M v‖ ≤ graphBound hd r * ‖v‖ := by
  rw [←synth_norm,promote_apply,U.norm_map,synth_norm]
  refine ((quant hd M 1).le_opNorm v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [←phi_quant,doubled_one,Matrix.mul_one]
  refine ((phi hd).toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have hm : ‖M‖ ≤ r := hr
  have ht : Mᵀ = Mᴴ := by ext; simp
  rw [ht,sq]
  apply (Matrix.l2_opNorm_mul _ _).trans
  rw [Matrix.l2_opNorm_conjTranspose]
  exact mul_self_le_mul_self (norm_nonneg M) hm

theorem Covers.core {U : Lift d} {M : Mat d} (h : Covers U M) (hd : 0 < d)
    (hi : IsUnit M.det) {r : ℝ} (hr : ‖supplementEuclideanMatrixDot M‖ ≤ r)
    (hs : ‖supplementEuclideanMatrixDot M⁻¹‖ ≤ r) : CoreBounds hd U (graphBound hd r) := by
  refine ⟨by unfold graphBound; positivity,⊤,?_,
    ((promote hd U M).restrictScalars ℝ).toLinearMap.comp (⊤ : Submodule ℝ (FockH d)).subtype,
    ((promote hd U.symm M⁻¹).restrictScalars ℝ).toLinearMap.comp (⊤ : Submodule ℝ (FockH d)).subtype,
    fun x => promote_norm hd _ _ hr x,fun x => promote_norm hd _ _ hs x,
    fun x => h.embed_promote hd x,fun x => (h.inverse hi).embed_promote hd x⟩
  exact Function.Surjective.denseRange fun x => ⟨⟨x,Submodule.mem_top⟩,rfl⟩

variable {Q : Mat d} {c C : ℝ}

theorem Frame.core (f : Frame Q) (hd : 0 < d) (hQ : Q.PosDef)
    (hc : 0 < c) (hC : c ≤ C) (hq : Sandwich Q c C) :
    CoreBounds hd f.unitary (graphBound hd (Real.sqrt (C/c))) :=
  Covers.core f.covariance hd (SymplecticGroup.symplectic_det f.symplectic)
    (f.uniform hQ hc hC hq).2.1 (f.uniform hQ hc hC hq).2.2

#print axioms Frame.core
end Flandrin.Graph
