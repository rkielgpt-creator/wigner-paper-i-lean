module
public import WalkAffine

@[expose] public section

/-!
# Sampling the normalized body by an affine change of variables

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 11-18 and 157-161 at da01ca20. The same normalization
acts on the center and on each of the independent samples.
-/
noncomputable section
namespace Wigner.Walk
open MeasureTheory Real

variable {K : Set ℂ}

/-- Center a point, whiten it and rescale the image to area π. -/
def normalizePoint (hk : IsCompact K) (hi : (interior K).Nonempty) (z : ℂ) :=
  normalizeFactor K (whitening hk hi) • whitening hk hi (z - bodyMean K)

theorem continuous_normalizePoint (hk : IsCompact K) (hi : (interior K).Nonempty) :
    Continuous (normalizePoint hk hi) := by
  have hc : Continuous (whitening hk hi) := (whitening hk hi).toContinuousLinearEquiv.continuous
  unfold normalizePoint
  fun_prop

theorem map_normalizePoint (hk : IsCompact K) (hi : (interior K).Nonempty) :
    (bodyLaw K).map (normalizePoint hk hi) = uniformPoint (isotropicBody hk hi) := by
  have hv := volume.measure_pos_of_nonempty_interior hi
  let L := whitening hk hi
  let A := L.trans (LinearEquiv.smulOfNeZero ℝ ℂ _ (normalizeFactor_pos hk hv L).ne')
  have he : normalizePoint hk hi = fun z => A z + -A (bodyMean K) := by
    funext z
    rw [← sub_eq_add_neg, ← map_sub]
    rfl
  calc
    _ = bodyLaw (isotropicBody hk hi) := by
      change _ = bodyLaw (normalizePoint hk hi '' K)
      rw [he, bodyLaw_map hk hv A]
    _ = _ := by
      rw [bodyLaw, uniformPoint, isotropicBody_volume, ENNReal.ofReal_inv_of_pos pi_pos]

#print axioms continuous_normalizePoint
#print axioms map_normalizePoint
end Wigner.Walk
