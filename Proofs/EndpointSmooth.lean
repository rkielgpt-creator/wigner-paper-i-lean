module
public import EndpointStrip

@[expose] public section

/-!
# Uniform real C² convergence of the endpoint radii

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's `strip.tex` at 735b4bc4, lines 337-343. We use Account 5's
`EndpointStrip` derivative identities and `RealEndpoint` amplitude balance.
-/

noncomputable section
namespace Wigner.Strip.Endpoint
open Real Filter Topology

theorem radius_C2 (k : ℕ) : ContDiff ℝ 2 (radius k) := by
  unfold radius
  fun_prop

/-- One bound for the value error and both derivatives at every real angle. -/
theorem endpoint_C2_bound {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    max |radius k t - 1| (max |deriv (radius k) t| |deriv (deriv (radius k)) t|) ≤
      (k:ℝ)^2 * amplitude k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hd := amplitude_pos hk
  rw [radius_second, radius_deriv]
  refine max_le ?_ (max_le ?_ ?_)
  · rw [radius, add_sub_cancel_left, abs_mul, abs_of_pos hd]
    exact (mul_le_of_le_one_right hd.le (abs_cos_le_one _)).trans
      (le_mul_of_one_le_left hd.le (one_le_pow₀ hk'))
  · rw [abs_mul, abs_mul, abs_neg, abs_of_pos hd, abs_of_nonneg (show 0 ≤ (k:ℝ) by positivity),
      mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (Nat.cast_nonneg k) (abs_sin_le_one _)).trans
        (le_self_pow₀ hk' (by decide))) hd.le
  · rw [abs_mul, abs_mul, abs_neg, abs_of_pos hd, abs_of_nonneg (sq_nonneg (k:ℝ))]
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)

/-- Convergence on the full real line in the maximum of the three uniform norms. -/
theorem endpoint_C2 :
    TendstoUniformly
      (fun k : ℕ => fun t : ℝ => (radius k t, deriv (radius k) t, deriv (deriv (radius k)) t))
      (fun _ => (1, 0, 0)) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 4
    (show (0:ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop 1, ht.eventually
    (gt_mem_nhds (show (0:ℝ) < ε^2 by positivity))] with k hk h
  change (k:ℝ)^4 * (2⁻¹:ℝ)^k < ε^2 at h
  have hd := amplitude_pos hk
  have ha : amplitude k ^ 2 ≤ (2⁻¹:ℝ)^k := by
    rw [inv_pow, ← one_div, le_div_iff₀ (by positivity), ← balance k hk]
    exact le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.mpr (by exact_mod_cast hk))
  have hs : (k:ℝ)^2 * amplitude k < ε := by
    apply (sq_lt_sq₀ (by positivity) hε.le).mp
    rw [mul_pow, ← pow_mul]
    exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans_lt h
  intro t
  rw [dist_comm]
  simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
  exact (endpoint_C2_bound hk t).trans_lt hs

#print axioms radius_C2
#print axioms endpoint_C2_bound
#print axioms endpoint_C2
end Wigner.Strip.Endpoint
