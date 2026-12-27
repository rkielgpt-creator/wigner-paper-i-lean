module
public import ShiftDifferentialMatrix

@[expose] public section

/-! Equality of a linear graph-domain formula with the Williamson
operator follows by testing individual Hermite coordinates in the
diagonalizing frame. -/

noncomputable section
namespace Flandrin.Graph
open FixedCount.Oscillator Wigner.SupplementPV
open scoped Matrix ENNReal

variable {d : ℕ} {hd : 0 < d} {c C K : ℝ} {Q : ShiftMatrix d}

def Frame.coreFormula (f : Frame Q) (hd : 0 < d)
    (A : FockH d →L[ℝ] PhysicalH d) : Prop :=
  ∀ (i : Fin d → ℕ) (z : ℂ) (y : FockH d),
    embed hd y = f.unitary.symm (embed hd (lp.single 2 i z)) →
      ∀ k, bargmann d (f.unitary (A y)) k =
        (ratio f.rates k : ℂ) * ((lp.single 2 i z : FockH d) k)

theorem Frame.graph_unique (f : Frame Q) (hQ : Q.PosDef)
    (hc : 0 < c) (hC : c ≤ C) (hq : Sandwich Q c C)
    (hu : CoreBounds hd f.unitary K)
    (A : FockH d →L[ℝ] PhysicalH d) (hA : f.coreFormula hd A) :
    ∃ B : GraphEquiv d, Resolves hd B (K*c⁻¹) ∧ B.toContinuousLinearMap = A := by
  obtain ⟨B,hB,hdiag⟩ := f.graph hd hQ hc hC hq hu
  obtain ⟨V,_,_,_,hinv⟩ := hu.transport
  refine ⟨B,hB,?_⟩
  have hsingle (i : Fin d → ℕ) (z : ℂ) :
      B (V.symm (lp.single 2 i z)) = A (V.symm (lp.single 2 i z)) := by
    obtain ⟨y,hy,he⟩ := hdiag (lp.single 2 i z)
    have hy' := embed_injective hd (hy.trans (hinv _).symm)
    rw [← hy']
    apply f.unitary.injective
    apply (bargmann d).injective
    ext k
    exact (he k).trans (hA i z y hy k).symm
  have he : B.toContinuousLinearMap.comp V.symm.toContinuousLinearMap =
      A.comp V.symm.toContinuousLinearMap := by
    apply lp.ext_continuousLinearMap (p := 2) (𝕜 := ℝ) ENNReal.ofNat_ne_top
    intro i
    exact ContinuousLinearMap.ext fun z => hsingle i z
  apply ContinuousLinearMap.ext
  intro x
  have hx := congrArg (fun T : FockH d →L[ℝ] PhysicalH d => T (V x)) he
  change B (V.symm (V x)) = A (V.symm (V x)) at hx
  rw [V.symm_apply_apply] at hx
  exact hx

theorem resolution_of_frames (hd : 0 < d) (A : OperatorMap d) (hc : 0 < c) (hC : c ≤ C)
    (h : ∀ Q : ShiftMatrix d, Q.PosDef → Sandwich Q c C →
      ∃ f : Frame Q, CoreBounds hd f.unitary K ∧ f.coreFormula hd (A Q)) :
    MatrixResolution hd A c C (K*c⁻¹) := by
  intro Q hp hq
  obtain ⟨f,hu,hf⟩ := h Q hp hq
  exact f.graph_unique hp hc hC hq hu (A Q) hf

#print axioms Frame.graph_unique
#print axioms resolution_of_frames
end Flandrin.Graph
