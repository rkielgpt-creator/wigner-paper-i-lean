module
public import RealEndpoint
public import Mathlib.Analysis.SpecialFunctions.Stirling

@[expose] public section

/-!
# The endpoint Poisson mass and the sharp ratio
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's strip.tex 337-358 at 735b4bc4, using Account 5's RealEndpoint
definitions and amplitude balance, and Mathlib's Stirling formula.
The ratio here uses the signed real component in Account 5's convention.
-/
noncomputable section
namespace Wigner.Strip.Endpoint
open Real Filter Topology

/-- Mathlib's Stirling sequence absorbs a factor of √2 in its denominator. -/
theorem mass_mode_stirling (k : ℕ) :
    √(k:ℝ) * mass k k = (√2)⁻¹ * (Stirling.stirlingSeq k)⁻¹ := by
  rw [mass, Stirling.stirlingSeq, inv_div, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    div_pow, ← Real.exp_natCast_mul, mul_one, Real.exp_neg]
  field_simp

theorem mass_mode_tendsto :
    Tendsto (fun k : ℕ => √(k:ℝ) * mass k k) atTop (𝓝 ((√(2 * π))⁻¹)) := by
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), mul_inv]
  exact (tendsto_const_nhds.mul (Stirling.tendsto_stirlingSeq_sqrt_pi.inv₀
    (by positivity))).congr' (.of_forall fun k => (mass_mode_stirling k).symm)

/-- Factor the normalized square into the scaled Poisson mass and the two
relative shell terms. The identity holds at every positive frequency. -/
theorem cross_ratio_eq {k : ℕ} (hk : 1 ≤ k) :
    cross k ^ 2 / (vacuum k * (k:ℝ)) =
      (√(k:ℝ) * mass k k) * ((meanProjection k / (amplitude k * exp (-(k:ℝ)))) ^ 2 /
        (vacuum k / exp (-(k:ℝ)))) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have ha := amplitude_pos hk
  have hb : (k:ℝ) * (amplitude k ^ 2 * 2^k) = √(k:ℝ) := by
    calc
      _ = √(k:ℝ) * (√(k:ℝ) * (amplitude k ^ 2 * 2^k)) := by
        rw [← mul_assoc (√(k:ℝ)), Real.mul_self_sqrt hk'.le]
      _ = _ := by rw [balance k hk, mul_one]
  by_cases hv : vacuum k = 0
  · simp [hv]
  unfold cross mass
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow (2:ℝ), ← hb]
  field_simp

theorem cross_ratio_of_limits
    (hv : Tendsto (fun k : ℕ => vacuum k / exp (-(k:ℝ))) atTop (𝓝 1))
    (hp : Tendsto (fun k : ℕ => meanProjection k / (amplitude k * exp (-(k:ℝ))))
      atTop (𝓝 1)) :
    Tendsto (fun k : ℕ => cross k ^ 2 / (vacuum k * (k:ℝ))) atTop (𝓝 ((√(2 * π))⁻¹)) := by
  have h := mass_mode_tendsto.mul ((hp.pow 2).div hv one_ne_zero)
  rw [one_pow, div_one, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (cross_ratio_eq hk).symm

#print axioms mass_mode_stirling
#print axioms mass_mode_tendsto
#print axioms cross_ratio_eq
#print axioms cross_ratio_of_limits
end Wigner.Strip.Endpoint
