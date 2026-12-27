module
public import SupplementGraphPair

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix Matrix.Norms.Operator
variable {E : Type*} [TopologicalSpace E] {T : E → Mat d} {x : E}

theorem chart_strong (hd : 0 < d) (ht : ContinuousAt T x)
    (hs : ∀ᶠ y in 𝓝 x, T y ∈ Matrix.symplecticGroup (Fin d) ℝ)
    (hi : IsUnit (T x + 1).det) (v : PhysicalH d) :
    ContinuousAt (fun y => chartLift (T y) v) x := by
  have hu : IsUnit (T x + 1) := (Matrix.isUnit_iff_isUnit_det _).mpr hi
  have hc := ht.add (continuousAt_const (y := (1:Mat d)))
  have ha : ContDiffAt ℝ 3 Ring.inverse (T x + 1) := by
    obtain ⟨u,he⟩ := hu
    rw [← he]
    exact contDiffAt_ringInverse ℝ u
  have hx : ContinuousAt (fun y => cayleyChart (T y)) x := by
    simp_rw [cayleyChart,Matrix.nonsing_inv_eq_ringInverse]
    exact (continuousAt_const.mul (ht.sub continuousAt_const)).mul (ha.continuousAt.comp (f := fun y => T y + 1) (x := x) hc)
  apply (lineBody hd).strong hx _ (cayleyChart_regular hi) v
  filter_upwards [hs,hc.eventually (Units.isOpen.eventually_mem hu)] with y hy hz
  exact cayleyChart_symmetric ((Matrix.isUnit_iff_isUnit_det _).mp hz) hy

theorem chart_strongWithin (hd : 0 < d) {s : Set E} (ht : ContinuousWithinAt T s x)
    (hs : ∀ y ∈ s, T y ∈ Matrix.symplecticGroup (Fin d) ℝ)
    (hx : x ∈ s) (hi : IsUnit (T x + 1).det) (v : PhysicalH d) :
    ContinuousWithinAt (fun y => chartLift (T y) v) s x := by
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ hx] at ht ⊢
  exact chart_strong hd ht (Eventually.of_forall fun y => hs y.1 y.2) hi v

#print axioms chart_strongWithin
end Flandrin.Graph
