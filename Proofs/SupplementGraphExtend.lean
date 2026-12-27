module
public import SupplementGraphQuant

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix

theorem packet_ext (hd : 0 < d) {F G : FockH d →L[ℂ] PhysicalH d}
    {u v : PhysicalH d} (h : ∀ z, ⟪u,F (xPacket z)⟫ = ⟪v,G (xPacket z)⟫) (x : FockH d) :
    ⟪u,F x⟫ = ⟪v,G x⟫ := by
  have he : (innerSL ℂ u).comp F = (innerSL ℂ v).comp G := by
    apply ContinuousLinearMap.ext_on (xPacket_dense hd)
    rintro _ ⟨z,rfl⟩
    exact h z
  exact DFunLike.congr_fun he x

theorem Covers.full {U : Lift d} {M : Mat d} (h : Covers U M) (hd : 0 < d)
    (a : Fin d → ℝ) (x y : FockH d) :
    ⟪U (synth d (quant hd M a x)),embed hd y⟫ =
    ⟪U (embed hd x),synth d (quant hd 1 a y)⟫ := by
  apply packet_ext hd (F := emb hd) (G := (syn d).comp (quant hd 1 a))
  intro w
  let u := U.toContinuousLinearEquiv.toContinuousLinearMap
  have he : ∀ z, ⟪emb hd (xPacket w),u (syn d (quant hd M a (xPacket z)))⟫ =
      ⟪syn d (quant hd 1 a (xPacket w)),u (emb hd (xPacket z))⟫ := by
    intro z
    have hh := congrArg conj (h.quadratic hd a z w)
    simp only [inner_conj_symm] at hh
    exact hh
  have hh := packet_ext hd (F := u.comp ((syn d).comp (quant hd M a)))
    (G := u.comp (emb hd)) he x
  have hh2 := congrArg conj hh
  simp only [inner_conj_symm] at hh2
  exact hh2

def promote (hd : 0 < d) (U : Lift d) (M : Mat d) : End d :=
  (bargmann d).toContinuousLinearMap.comp
    (U.toContinuousLinearEquiv.toContinuousLinearMap.comp ((syn d).comp (quant hd M 1)))

theorem promote_apply (hd : 0 < d) (U : Lift d) (M : Mat d) (x : FockH d) :
    synth d (promote hd U M x) = U (synth d (quant hd M 1 x)) :=
  (synth d).apply_symm_apply _

theorem Covers.embed_promote {U : Lift d} {M : Mat d} (h : Covers U M) (hd : 0 < d)
    (x : FockH d) : embed hd (promote hd U M x) = U (embed hd x) := by
  apply ext_inner_right ℂ
  intro v
  obtain ⟨y,rfl⟩ := (synth d).surjective v
  have he : ⟪embed hd (promote hd U M x),synth d y⟫ =
      ⟪synth d (promote hd U M x),embed hd y⟫ := synth_symmetric hd _ _
  rw [he,promote_apply,h.full,quant_one]

#print axioms Covers.embed_promote
end Flandrin.Graph
