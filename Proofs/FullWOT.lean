module
public import PhysicalCut

@[expose] public section
namespace Flandrin
open MeasureTheory Filter Set
open scoped Topology ComplexInnerProductSpace
noncomputable section
/-- Actual ordinary weak-operator convergence, not merely a cluster point.
All refining ultrafilters give the same operator because their scalar limits
are the literal integrals on a dense coherent packet family. -/
theorem exhaustion_weak_tendsto {d:ℕ} (Q R:PhaseX d→ℝ) (hq:Measurable Q) (hr:Measurable R) (hR:∀x,0≤R x)
    (A:ℕ→PhysicalH d→L[ℂ]PhysicalH d) (hn:∀n,‖A n‖≤1) (ha:∀n,representsCut (regularCut Q R n) (A n))
    (L:PhysicalH d→L[ℂ]PhysicalH d) (hL:representsCut {x|Q x≤0} L) (F G:PhysicalH d) :
    Tendsto (fun n=>⟪G,A n F⟫) atTop (𝓝 ⟪G,L F⟫) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr; intro u hu
  obtain ⟨B,_,hB⟩:=contraction_cluster_any u A hn
  have he : representsCut {x|Q x≤0} B := by
    intro f g hi
    have hc:=complexCut_integral Q R (wignerPhase f g) hq hr hR hi
    have hw (n:ℕ) := ha n f g hi
    simp_rw [hw] at hc
    exact tendsto_nhds_unique (hc.mono_left hu) (hB f g)
  rw [←representsCut_unique he hL]
  exact hB F G
#print axioms exhaustion_weak_tendsto
end
end Flandrin
