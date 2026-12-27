module
public import WalkCovariance

@[expose] public section

/-!
# Convergence of the first two moments of uniform planar laws

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 157-161 at da01ca20. After normalization by area, the
covariance follows by subtracting the contribution of the mean from the
uncentered second moment.
-/
noncomputable section
namespace Wigner.Walk
open MeasureTheory Filter Topology

variable {K : Set ℂ} {S : ℕ → Set ℂ}

/-- Evaluate the covariance in a fixed direction using uncentered integrals. -/
theorem bodyCov_eq_moments (hk : IsCompact K) (hp : 0 < volume K) (v : ℂ) :
    bodyCov hk hp v = (∫ z, inner ℝ z v • z ∂bodyLaw K) -
      inner ℝ (bodyMean K) v • bodyMean K := by
  let _ := bodyLaw_finite hk hp
  have hi : Integrable (fun z : ℂ => z) (bodyLaw K) :=
    bodyLaw_integrable hk hp continuous_id
  have hz : (∫ z, inner ℝ (z - bodyMean K) v ∂bodyLaw K) = 0 := by
    simp_rw [real_inner_comm v]
    rw [integral_inner (f := fun z : ℂ => z - bodyMean K) (hi.sub (integrable_const (bodyMean K))),
      integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
    simp only [bodyMean, sub_self, inner_zero_right]
  change (∫ z, inner ℝ (z - bodyMean K) v • (z - bodyMean K) ∂bodyLaw K) = _
  simp_rw [smul_sub]
  rw [integral_sub (bodyLaw_integrable hk hp (by fun_prop))
    (bodyLaw_integrable hk hp (by fun_prop)), integral_smul_const, hz, zero_smul, sub_zero]
  simp_rw [inner_sub_left, sub_smul]
  rw [integral_sub (bodyLaw_integrable hk hp (by fun_prop))
    (bodyLaw_integrable hk hp (by fun_prop)), integral_smul]
  rfl

/-- Divide the converging raw integrals by the corresponding areas. -/
theorem tendsto_bodyLaw_integral (hk : IsCompact K) (hp : 0 < volume K)
    (ha : Tendsto (fun n => (volume (S n)).toReal) atTop (𝓝 (volume K).toReal))
    (hf : ∀ f : ℂ → ℂ, Continuous f → Tendsto (fun n => ∫ z in S n, f z) atTop
      (𝓝 (∫ z in K, f z))) (f : ℂ → ℂ) (hcont : Continuous f) :
    Tendsto (fun n => ∫ z, f z ∂bodyLaw (S n)) atTop (𝓝 (∫ z, f z ∂bodyLaw K)) := by
  simp only [bodyLaw, integral_smul_measure, ENNReal.toReal_inv]
  exact (ha.inv₀ (ENNReal.toReal_pos hp.ne' hk.measure_ne_top).ne').smul (hf f hcont)

/-- The means converge in the plane and the covariance maps converge on every vector. -/
theorem tendsto_bodyMoments (hk : IsCompact K) (hc : ∀ n, IsCompact (S n))
    (hp : 0 < volume K) (hn : ∀ n, 0 < volume (S n))
    (ha : Tendsto (fun n => (volume (S n)).toReal) atTop (𝓝 (volume K).toReal))
    (hf : ∀ f : ℂ → ℂ, Continuous f → Tendsto (fun n => ∫ z in S n, f z) atTop
      (𝓝 (∫ z in K, f z))) :
    Tendsto (fun n => bodyMean (S n)) atTop (𝓝 (bodyMean K)) ∧
      ∀ v : ℂ, Tendsto (fun n => bodyCov (hc n) (hn n) v) atTop (𝓝 (bodyCov hk hp v)) := by
  have hm : Tendsto (fun n => bodyMean (S n)) atTop (𝓝 (bodyMean K)) :=
    tendsto_bodyLaw_integral hk hp ha hf id continuous_id
  refine ⟨hm, fun v => ?_⟩
  simp only [bodyCov_eq_moments]
  exact (tendsto_bodyLaw_integral hk hp ha hf (fun z => inner ℝ z v • z) (by fun_prop)).sub
    ((hm.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v))).smul hm)

#print axioms bodyCov_eq_moments
#print axioms tendsto_bodyLaw_integral
#print axioms tendsto_bodyMoments
end Wigner.Walk
