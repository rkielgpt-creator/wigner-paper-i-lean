module
public import WalkAffine

@[expose] public section

/-!
# Splitting the normalization into a scale and an affine symplectic map

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 11-17 and 53-56 at 32b38a93.
-/

noncomputable section
namespace Wigner.Walk
open MeasureTheory Real

/-- The positive inverse square root preserves orientation. -/
private theorem whitening_det_pos {K : Set ℂ} (hk : IsCompact K)
    (hi : (interior K).Nonempty) : 0 < LinearMap.det (whitening hk hi).toLinearMap := by
  have hp := (whitening_spec hk hi (volume.measure_pos_of_nonempty_interior hi)).1
  have hn := ((LinearMap.posSemidef_toMatrix_iff Complex.orthonormalBasisOneI).mpr hp).det_nonneg
  rw [LinearMap.det_toMatrix] at hn
  exact lt_of_le_of_ne hn (whitening hk hi).isUnit_det'.ne_zero.symm

/-- One positive scale and one determinant-one map work for all dilations
of the normalized body. Only the centering translation depends on the radius. -/
theorem isotropic_split {K : Set ℂ} (hk : IsCompact K) (hi : (interior K).Nonempty) :
    ∃ (t : ℝ) (A : ℂ ≃ₗ[ℝ] ℂ), 0 < t ∧ LinearMap.det A.toLinearMap = 1 ∧
      ∀ R : ℝ, ∃ b : ℂ, (fun z : ℂ => R • z) '' isotropicBody hk hi =
        (fun z => A z + b) '' ((fun z : ℂ => (R*t) • z) '' K) := by
  let L := whitening hk hi
  have hL : 0 < LinearMap.det L.toLinearMap := whitening_det_pos hk hi
  let d := √(LinearMap.det L.toLinearMap)
  have hd : 0 < d := Real.sqrt_pos.mpr hL
  let A := L.trans (LinearEquiv.smulOfNeZero ℝ ℂ d⁻¹ (inv_ne_zero hd.ne'))
  have hf := normalizeFactor_pos hk (volume.measure_pos_of_nonempty_interior hi) L
  refine ⟨normalizeFactor K L * d, A, mul_pos hf hd, ?_, ?_⟩
  · change LinearMap.det (d⁻¹ • L.toLinearMap) = 1
    rw [LinearMap.det_smul, Complex.finrank_real_complex, inv_pow,
      show d ^ 2 = LinearMap.det L.toLinearMap from Real.sq_sqrt hL.le, inv_mul_cancel₀ hL.ne']
  · intro R
    refine ⟨-(R • (normalizeFactor K L • L (bodyMean K))), ?_⟩
    rw [isotropicBody, normalizedBody, Set.image_image, Set.image_image]
    refine Set.image_congr fun z _ => ?_
    rw [map_sub, smul_sub, smul_sub, sub_eq_add_neg, map_smul,
      show A z = d⁻¹ • L z from rfl, mul_smul, mul_smul, smul_inv_smul₀ hd.ne']

#print axioms isotropic_split
end Wigner.Walk
