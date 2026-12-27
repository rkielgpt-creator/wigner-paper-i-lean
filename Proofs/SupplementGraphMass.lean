module
public import SupplementGraphPlancherel

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix FourierTransform SchwartzMap

theorem matrix_change (A : Mat d) (ha : A.det ≠ 0) (g : Phase d → ℝ)
    (hg : Continuous g) :
    (∫ x, g (A *ᵥ x)) = |A.det⁻¹| * ∫ y, g y := by
  have hd : LinearMap.det A.mulVecLin ≠ 0 := by rw [Matrix.det_mulVecLin]; exact ha
  have ha := Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd
  have hc := integral_map (μ := volume) A.mulVecLin.continuous_of_finiteDimensional.aemeasurable
    hg.aestronglyMeasurable
  rw [ha,integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),Matrix.det_mulVecLin] at hc
  exact hc.symm

def mass (F : Params d → Params d → ℂ) := ∫ s, ‖coherentElement F s (-s)‖^2

theorem element_mass (L : Mat d) : mass (element L) = mass (element (0 : Mat d)) := by
  have he (Q : Mat d) : mass (element Q) =
      |(freq d).det⁻¹| * ∫ x, ‖gaussian Q x‖^2 := by
    unfold mass
    simp_rw [element_opposite]
    have hf : Continuous (fun x : Phase d => ‖𝓕 (gaussian Q) (WithLp.toLp 2 x)‖^2) := by
      exact (((𝓕 (gaussian Q)).continuous.comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : JIx d => ℝ)).symm.continuous).norm).pow _
    rw [matrix_change _ (freq_det d) _ hf,←(gaussian Q).integral_norm_sq_fourier]
    congr 1
    exact (PiLp.volume_preserving_toLp (JIx d)).integral_comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : JIx d => ℝ)).symm.toHomeomorph.measurableEmbedding
      (fun ξ => ‖𝓕 (gaussian Q) ξ‖^2)
  rw [he,he]
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change ‖gaussian L (WithLp.toLp 2 (WithLp.ofLp x))‖^2 =
    ‖gaussian 0 (WithLp.toLp 2 (WithLp.ofLp x))‖^2
  simp only [gaussian_apply,norm_mul,phaseFactor_norm]

#print axioms element_mass
end Flandrin.Graph
