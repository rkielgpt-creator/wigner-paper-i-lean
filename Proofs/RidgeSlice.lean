module
public import WignerMarginal

@[expose] public section

/-!
# Angular slice formula with Schwartz representatives of the rotated waves
-/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Set Topology
open scoped ComplexConjugate SchwartzMap

def ray (t q p : ℝ) : ℂ := circleMap 0 1 t * coordinate q p

theorem wignerLp_ray {h : ℝ} (hh : 0 < h) (t : ℝ) (f g : WaveSpace) (q p : ℝ) :
    wignerLp h f g (ray t q p) =
      wigner h (oscillatorRotation hh t f) (oscillatorRotation hh t g) q p := by
  rw [ray, ← wignerLp_covariance hh, wignerLp]
  simp [coordinate]

theorem wignerLp_schwartz (h : ℝ) (f g : 𝓢(ℝ, ℂ)) (z : ℂ) :
    wignerLp h (f.toLp 2) (g.toLp 2) z = wigner h f g z.re z.im := by
  rw [wignerLp]
  apply wigner_ae
  · exact f.coeFn_toLp (p := 2) (by norm_num)
  · exact g.coeFn_toLp (p := 2) (by norm_num)

theorem angular_schwartz_slice {h : ℝ} (hh : 0 < h) (t : ℝ) (f g : 𝓢(ℝ, ℂ)) (q : ℝ) :
    (∫ p : ℝ, wignerLp h ((oscillatorRotation hh t).symm (f.toLp 2))
      ((oscillatorRotation hh t).symm (g.toLp 2)) (ray t q p)) = f q * conj (g q) := by
  simp_rw [wignerLp_ray hh, LinearIsometryEquiv.apply_symm_apply,
    wigner_ae h q _ (f.coeFn_toLp (p := 2) (by norm_num)) (g.coeFn_toLp (p := 2) (by norm_num))]
  exact wigner_marginal hh f g q

theorem angular_schwartz_ridge {h : ℝ} (hh : 0 < h) (t : ℝ) (f g : 𝓢(ℝ, ℂ)) (b : ℝ → ℂ) :
    (∫ q : ℝ, b q * ∫ p : ℝ, wignerLp h ((oscillatorRotation hh t).symm (f.toLp 2))
      ((oscillatorRotation hh t).symm (g.toLp 2)) (ray t q p)) =
    ∫ q : ℝ, b q * (f q * conj (g q)) := by
  simp_rw [angular_schwartz_slice hh t f g]

#print axioms angular_schwartz_slice
#print axioms angular_schwartz_ridge
end Wigner.Fock
