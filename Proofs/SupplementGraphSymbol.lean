module
public import SupplementGraphDomain

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix

theorem embed_ext (hd : 0 < d) {v w : PhysicalH d}
    (h : ∀ y, ⟪v,embed hd y⟫ = ⟪w,embed hd y⟫) : v = w := by
  have he : innerSL ℂ v = innerSL ℂ w := by
    apply ContinuousLinearMap.ext_on (packet_span_dense d)
    rintro _ ⟨z,rfl⟩
    have hz := h (xPacket z)
    rw [embed_packet] at hz
    exact hz
  exact ext_inner_right ℂ (fun u => DFunLike.congr_fun he u)

theorem Covers.transfer {U : Lift d} {M : Mat d} (h : Covers U M) (hd : 0 < d)
    (a : Fin d → ℝ) (x y : FockH d) (hx : U (embed hd x) = embed hd y) :
    U (synth d (quant hd M a x)) = synth d (quant hd 1 a y) := by
  apply embed_ext hd
  intro z
  have hi : Covers (LinearIsometryEquiv.refl ℂ (PhysicalH d)) 1 := by
    intro u v w
    rw [Matrix.one_mulVec]
    rfl
  rw [h.full,hx]
  exact (hi.full hd a y z).symm

def symbol (hd : 0 < d) : Mat d →ₗ[ℝ] (FockH d →L[ℝ] PhysicalH d) where
  toFun Q := ((syn d).comp (phi hd (rotate Q))).restrictScalars ℝ
  map_add' := by
    intro Q S
    apply ContinuousLinearMap.ext
    intro x
    change syn d (phi hd (rotate (Q+S)) x) = syn d (phi hd (rotate Q) x) +
      syn d (phi hd (rotate S) x)
    rw [rotate,Matrix.mul_add,Matrix.add_mul,map_add,FunLike.coe_add,Pi.add_apply,map_add]
    rfl
  map_smul' := by
    intro c Q
    apply ContinuousLinearMap.ext
    intro x
    change syn d (phi hd (rotate (c • Q)) x) = c • syn d (phi hd (rotate Q) x)
    rw [rotate,Matrix.mul_smul,Matrix.smul_mul,map_smul,FunLike.coe_smul,Pi.smul_apply,
      ← Complex.coe_smul,map_smul]
    erw [Complex.coe_smul]

variable {Q : Mat d} {c C : ℝ}

theorem Frame.symbol_apply (f : Frame Q) (hd : 0 < d) (x : FockH d) :
    symbol hd Q x = synth d (quant hd (frameMat f.data) f.rates x) := by
  change synth d (phi hd (rotate Q) x) = _
  rw [rotate_pull f.symplectic,f.diagonal]
  change synth d (phi hd (frameMat f.data * rotate (doubled f.rates) * _) x) = _
  rw [rotate_diag,phi_quant]

theorem Frame.symbol_bargmann (f : Frame Q) (hd : 0 < d) (x y : FockH d)
    (he : f.unitary (embed hd x) = embed hd y) (k : OccupationDot d) :
    bargmann d (f.unitary (symbol hd Q x)) k = (ratio f.rates k : ℂ) * y k := by
  rw [f.symbol_apply,Covers.transfer f.covariance hd f.rates x y he]
  change (synth d).symm (synth d _) k = _
  rw [ContinuousLinearEquiv.symm_apply_apply,quant_diag]

theorem resolution (hd : 0 < d) (hc : 0 < c) (hC : c ≤ C)
    (Q : Mat d) (hQ : Q.PosDef) (hq : Sandwich Q c C) :
    ∃ B : GraphEquiv d, Resolves hd B (graphBound hd (Real.sqrt (C/c))*c⁻¹) ∧
      B.toContinuousLinearMap = symbol hd Q := by
  obtain ⟨f⟩ := frame_exists hQ
  have hu := f.core hd hQ hc hC hq
  obtain ⟨B,hB,hdiag⟩ := f.graph hd hQ hc hC hq hu
  obtain ⟨V,_,_,he,_⟩ := hu.transport
  refine ⟨B,hB,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y,hy,hk⟩ := hdiag (V x)
  rw [he,f.unitary.symm_apply_apply] at hy
  have hxy := embed_injective hd hy
  subst y
  apply f.unitary.injective
  apply (bargmann d).injective
  ext k
  exact (hk k).trans (f.symbol_bargmann hd x (V x) (he x).symm k).symm

#print axioms resolution
end Flandrin.Graph
