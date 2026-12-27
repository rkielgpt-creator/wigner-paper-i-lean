module
public import OpposingExtFubini

@[expose] public section
noncomputable section
namespace Flandrin.OpposingShell
open MeasureTheory Real Set InverseCutoff OpposingGlobal OpposingGlobal.Swap OpposingCutoff.Small
open Wigner.Opposing.Tube OpposingTemporal.Stationary.Low
open scoped ComplexConjugate ComplexInnerProductSpace

def exteriorDifference (A : Four → Four → ℝ × ℝ → ℂ)
    (s a R T : ℝ) (f g : OpposingCutoff.Small.Space Four) (z : Four × Four) : ℂ :=
  exteriorForm A exteriorOne exteriorOne f g z -
    exteriorForm A (diskMask (s/2)) (annularMask a R) f g z -
    exteriorForm A (annularMask s T) (diskMask T) f g z

theorem exterior_difference_bound {D s a R T : ℝ} (hD : 0 ≤ D)
    (A : Four → Four → ℝ × ℝ → ℂ)
    (hc : ∀ X Y, exteriorMask s a R T Y X ≠ 0 →
      ‖∫ p, A X Y p‖ ≤ D * wideDecay X * wideDecay Y)
    (f g : OpposingCutoff.Small.Space Four) :
    ‖∫ z, exteriorDifference A s a R T f g z ∂volume.prod volume‖ ≤
      3*D * (wideDecayNorm^2 * ‖f‖ * ‖g‖) := by
  refine (norm_integral_le_of_norm_le ((wide_major_integrable f g).const_mul (3*D)) ?_).trans ?_
  · filter_upwards with z
    by_cases hz : exteriorMask s a R T z.1 z.2 = 0
    · have he : exteriorDifference A s a R T f g z =
          f z.1 * conj (g z.2) * exteriorMask s a R T z.1 z.2 * ∫ p, A z.2 z.1 p := by
        simp only [exteriorDifference,exteriorForm,exteriorTest,exteriorOne,exteriorMask,
          spatialMasks,retainedMasks,Complex.ofReal_one]
        ring
      rw [he,hz,mul_zero,zero_mul,norm_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (norm_nonneg _) (wideDecay_pos _).le)
        (mul_nonneg (norm_nonneg _) (wideDecay_pos _).le))
    have ht (P Q : EnergyMask) : ‖exteriorForm A P Q f g z‖ ≤ D * wideMajor f g z :=
      exterior_test_bound P Q f g (hc z.2 z.1 hz)
    unfold exteriorDifference
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add ((norm_sub_le _ _).trans (add_le_add
      (ht exteriorOne exteriorOne) (ht (diskMask (s/2)) (annularMask a R))))
        (ht (annularMask s T) (diskMask T))).trans_eq ?_
    ring
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (wide_major_mass f g) (by positivity)

#print axioms exterior_difference_bound
end Flandrin.OpposingShell
