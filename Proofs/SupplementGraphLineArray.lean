module
public import SupplementGraphLinePrinciple

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV Set InverseCutoff
open scoped Topology Matrix.Norms.Operator ENNReal Real

variable {d : ℕ}

open WignerPaperISteinStreet
namespace MatrixStreet

open scoped Flandrin.Graph.MatrixStreet Matrix

theorem lineArray_rebase {r σ : ℝ} {m : ℕ} (he : r = σ*(1/2:ℝ)^m) (R : ℝ) (n j : ℕ) :
    lineArray m j (shrinkBump σ ∘ normalizedOdd R r n) =
      partialOdd (R⁻¹/2/(2*π)) r (cutoffScale n)⁻¹ j := by
  funext t
  unfold lineArray partialOdd
  apply Finset.sum_congr rfl
  intro k _
  have hs : scale r k = σ * scale 1 (m+k) := by
    unfold scale
    rw [he,pow_add]
    ring
  simp only [Function.comp_apply,shrinkBump,normalizedOdd,Complex.real_smul,hs,
    ofReal_inv,ofReal_mul,mul_inv_rev,←mul_assoc]
  rw [show σ⁻¹ * (t / scale 1 (m+k)) = t / (σ * scale 1 (m+k)) from by
    simp only [div_eq_mul_inv,mul_inv_rev]; ring]

theorem kernel_line_array (d : ℕ) (e : ℝ) (u : ℝ × ℝ) {w σ : ℝ} {m : ℕ}
    (he : w/(4*π) = σ*(1/2:ℝ)^m) (R : ℝ) (n j : ℕ) :
    stripKernel (shearAxis d e) (shearAxis d (-e)) u (oddLeg w R n j) =
      fun t => (lineAmplitude d e u t * lineArray m j
        (shrinkBump σ ∘ normalizedOdd R (w/(4*π)) n) t) * plusPhase t R := by
  rw [lineArray_rebase he]
  funext t
  unfold stripKernel oddLeg lineAmplitude linePhase
  ring

#print axioms kernel_line_array
end MatrixStreet
end Flandrin.Graph
