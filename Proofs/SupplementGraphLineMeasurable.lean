module
public import SupplementGraphLineArray

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV Set InverseCutoff
open scoped Topology Matrix.Norms.Operator ENNReal Real

variable {d : ℕ}

open WignerPaperISteinStreet
namespace MatrixStreet

open scoped Flandrin.Graph.MatrixStreet Matrix

theorem oddLeg_continuous (w R : ℝ) (n j : ℕ) : Continuous (oddLeg w R n j) := by
  have hc (k : ℕ) : Continuous (normalizedOdd R (w/(4*π)) n k) :=
    profile_smooth.continuous.comp (show Continuous (fun t : ℝ =>
      ((scale (w/(4*π)) k / (scale (w/(4*π)) k + R⁻¹/2/(2*π)),
        (cutoffScale n)⁻¹ * scale (w/(4*π)) k),t)) from continuous_const.prodMk continuous_id)
  have hs : Continuous (fun t => partialOdd (R⁻¹/2/(2*π)) (w/(4*π)) (cutoffScale n)⁻¹ j t) := by
    apply continuous_finsetSum
    intro k _
    exact continuous_const.mul ((hc k).comp (continuous_id.div_const _))
  exact (show Continuous (linePhase R) from by unfold linePhase plusPhase;fun_prop).mul
    (continuous_const.mul hs)

theorem stripKernel_measurable {P Q : Mat d} {u : ℝ × ℝ} {κ : ℝ → ℂ}
    (hc : Continuous κ) : Measurable (stripKernel P Q u κ) := by
  have hd : Continuous (fun y => (denominator P Q u y).det) := by
    unfold denominator pencil mix
    fun_prop
  have h : Measurable (stripAmplitude P Q u) := by
    exact Real.continuous_sqrt.measurable.comp (measurable_const.div hd.measurable).norm
  exact hc.measurable.mul (Complex.continuous_ofReal.measurable.comp h)

#print axioms oddLeg_continuous
#print axioms stripKernel_measurable
end MatrixStreet
end Flandrin.Graph
