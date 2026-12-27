module
public import SupplementGraphWeyl
public import WignerSupplementCoherentActualDerivativesDot
@[expose] public section

noncomputable section
namespace Wigner.SupplementPV
open Flandrin Flandrin.Graph Complex MeasureTheory Matrix
open scoped ComplexInnerProductSpace Matrix Topology

variable {d : ℕ}

/-- The two presentations of the coherent kernel agree on the physical
Cayley branch.  The determinant identity accounts for the opposite
conventions for the symplectic matrix. -/
theorem coherent_physical (L : Mat d) (hl : L.IsSymm)
    (hp : 0 < (1 + Matrix.J (Fin d) ℝ * L).det) (z w : Fin d → ℂ) :
    ⟪normalizedCoherentDot w, physical L (normalizedCoherentDot z)⟫ =
      normalizedCayleyWeylDot (Matrix.J (Fin d) ℝ) L z w := by
  have he : (1 - paperJ d * L).det = (1 + Matrix.J (Fin d) ℝ * L).det := by
    rw [paperJ_eq, neg_mul, sub_neg_eq_add]
  have hr : IsUnit (1 - paperJ d * L).det := isUnit_iff_ne_zero.mpr (he.symm ▸ hp.ne')
  have hf : metaplecticAmplitudeDot (Matrix.J (Fin d) ℝ) L = (factor L:ℂ)⁻¹ := by
    rw [metaplecticAmplitude_positiveRoot_dot _ _ hp, factor, ←cayley_det_sign hl, he, abs_of_pos hp]
  have hc : normalizedCoherentWeylDot L z w =
      ⟪normalizedCoherentDot w, (factor L:ℂ)⁻¹ • physical L (normalizedCoherentDot z)⟫ :=
    total_packet hl hr (coherentParamDot z) (coherentParamDot w)
      (Real.sqrt (gramMass d):ℂ)⁻¹ (Real.sqrt (gramMass d):ℂ)⁻¹
  rw [normalizedCayleyWeylDot, hf, hc, inner_smul_right, inv_inv, mul_inv_cancel_left₀
      (ofReal_ne_zero.mpr (factor_pos hl hr).ne')]

#print axioms coherent_physical
def physicalFamily (P Q : Mat d) (p : XYDot) : PhysicalH d →L[ℂ] PhysicalH d :=
  (physical (coherentPhaseXYDot P Q p)).toContinuousLinearEquiv.toContinuousLinearMap

theorem coherent_physical_local (P Q : Mat d) (hP : P.IsSymm) (hQ : Q.IsSymm) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ Metric.ball (0 : XYDot) r, ∀ z w : Fin d → ℂ,
      ⟪normalizedCoherentDot w, physicalFamily P Q p (normalizedCoherentDot z)⟫ =
        normalizedCayleyWeylDot (Matrix.J (Fin d) ℝ) (coherentPhaseXYDot P Q p) z w := by
  let D := fun p => (1 + Matrix.J (Fin d) ℝ * coherentPhaseXYDot P Q p).det
  have hc : Continuous D := by
    unfold D coherentPhaseXYDot
    fun_prop
  have hp : 0 < D 0 := by simp [D,coherentPhaseXYDot]
  obtain ⟨r,hr,hrp⟩ := Metric.eventually_nhds_iff.mp
    (hc.continuousAt.eventually (lt_mem_nhds hp))
  refine ⟨r, hr, ?_⟩
  intro p h z w
  exact coherent_physical _ ((hP.smul p.1).add (hQ.smul p.2)) (hrp h) z w

#print axioms coherent_physical_local
end Wigner.SupplementPV
