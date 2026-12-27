module
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section

/-!
# Area of the normalized planar body

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 11-17 at e006c634.

We write `L` for the invertible linear map applied after centering and
`normalizedBody` for the resulting set after rescaling. The area calculation
works for any such map, including orientation-reversing ones. For a whitening
map the determinant calculation gives the manuscript's covariance formula.
-/

noncomputable section
namespace Wigner.Walk
open MeasureTheory Real

/-- Scale the image of a planar body to area π. -/
def normalizeFactor (K : Set ℂ) (L : ℂ ≃ₗ[ℝ] ℂ) : ℝ :=
  √(π / (|LinearMap.det L.toLinearMap| * (volume K).toReal))

/-- Center at `m`, apply `L` and rescale. -/
def normalizedBody (K : Set ℂ) (L : ℂ ≃ₗ[ℝ] ℂ) (m : ℂ) : Set ℂ :=
  (fun z => normalizeFactor K L • L (z - m)) '' K

theorem normalizeFactor_pos {K : Set ℂ} (hK : IsCompact K) (hvol : 0 < volume K)
    (L : ℂ ≃ₗ[ℝ] ℂ) : 0 < normalizeFactor K L :=
  Real.sqrt_pos.2 (div_pos pi_pos (mul_pos (abs_pos.mpr L.isUnit_det'.ne_zero)
    (ENNReal.toReal_pos hvol.ne' hK.measure_ne_top)))

theorem isCompact_normalizedBody {K : Set ℂ} (hK : IsCompact K)
    (L : ℂ ≃ₗ[ℝ] ℂ) (m : ℂ) : IsCompact (normalizedBody K L m) := by
  have hL : Continuous L := L.toContinuousLinearEquiv.continuous
  exact hK.image (by fun_prop)

theorem interior_nonempty_normalizedBody {K : Set ℂ} (hK : IsCompact K)
    (hint : (interior K).Nonempty) (L : ℂ ≃ₗ[ℝ] ℂ) (m : ℂ) :
    (interior (normalizedBody K L m)).Nonempty := by
  have hf := normalizeFactor_pos hK (volume.measure_pos_of_nonempty_interior hint) L
  have hL : IsOpenMap L := L.toContinuousLinearEquiv.isOpenMap
  have hop : IsOpenMap (fun z => normalizeFactor K L • L (z - m)) :=
    (isOpenMap_smul₀ hf.ne').comp (hL.comp (isOpenMap_sub_right m))
  exact (hint.image _).mono (hop.image_interior_subset K)

theorem volume_normalizedBody {K : Set ℂ} (hK : IsCompact K) (hvol : 0 < volume K)
    (L : ℂ ≃ₗ[ℝ] ℂ) (m : ℂ) :
    volume (normalizedBody K L m) = ENNReal.ofReal π := by
  have hd : 0 < |LinearMap.det L.toLinearMap| * (volume K).toReal :=
    mul_pos (abs_pos.mpr L.isUnit_det'.ne_zero) (ENNReal.toReal_pos hvol.ne' hK.measure_ne_top)
  have hbody : normalizedBody K L m =
      (normalizeFactor K L • L.toLinearMap) '' ((fun z => z - m) '' K) := by
    rw [Set.image_image]
    rfl
  rw [hbody, Measure.addHaar_image_linearMap, LinearMap.det_smul, Complex.finrank_real_complex,
    abs_mul, abs_of_nonneg (sq_nonneg _), Set.image_sub_right, measure_preimage_add_right]
  calc
    _ = ENNReal.ofReal (normalizeFactor K L ^ 2 * |LinearMap.det L.toLinearMap| *
        (volume K).toReal) := by
      rw [ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (abs_nonneg _)),
        ENNReal.ofReal_toReal hK.measure_ne_top]
    _ = _ := by
      rw [mul_assoc, normalizeFactor, Real.sq_sqrt (div_pos pi_pos hd).le, div_mul_cancel₀ _ hd.ne']

private lemma det_real_adjoint (A : Module.End ℝ ℂ) :
    LinearMap.det (LinearMap.adjoint A) = LinearMap.det A := by
  let b := Complex.orthonormalBasisOneI
  rw [← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_adjoint,
    Matrix.det_conjTranspose, LinearMap.det_toMatrix, star_trivial]

/-- The whitening equation forces the Jacobian of `L` to equal `1 / √(det C)`. -/
theorem sqrt_det_of_whitening (L : ℂ ≃ₗ[ℝ] ℂ) (C : Module.End ℝ ℂ)
    (h : L.toLinearMap * C * LinearMap.adjoint L.toLinearMap = 1) :
    √(LinearMap.det C) = |LinearMap.det L.toLinearMap|⁻¹ := by
  have hd := congrArg LinearMap.det h
  rw [map_mul, map_mul, map_one, det_real_adjoint] at hd
  have hc : LinearMap.det C = (LinearMap.det L.toLinearMap ^ 2)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    simpa only [sq, mul_assoc, mul_left_comm, mul_comm] using hd
  rw [hc, Real.sqrt_inv, Real.sqrt_sq_eq_abs]

/-- The manuscript's scale for any whitening map, in particular `C^(-1/2)`. -/
theorem normalizeFactor_of_whitening (K : Set ℂ) (L : ℂ ≃ₗ[ℝ] ℂ) (C : Module.End ℝ ℂ)
    (h : L.toLinearMap * C * LinearMap.adjoint L.toLinearMap = 1) :
    normalizeFactor K L = √(π * √(LinearMap.det C) / (volume K).toReal) := by
  rw [normalizeFactor, sqrt_det_of_whitening L C h, div_mul_eq_div_div, div_eq_mul_inv π]

#print axioms normalizeFactor_pos
#print axioms isCompact_normalizedBody
#print axioms interior_nonempty_normalizedBody
#print axioms volume_normalizedBody
#print axioms sqrt_det_of_whitening
#print axioms normalizeFactor_of_whitening

end Wigner.Walk
