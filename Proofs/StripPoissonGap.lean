module
public import RealEndpoint
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# A Poisson estimate within one integer of the mean

For the exponential comparison in Section 8.2 only a lower estimate
is necessary. The variance bound at the mode and an elementary comparison
of neighboring means give a numerical constant in place of a Stirling
asymptotic equivalent.
-/

noncomputable section
namespace Wigner.Oval.StripProfile
open Real Filter Topology

theorem poisson_near_mode {x : ℝ} {k : ℕ} (hx : 2 ≤ x)
    (hk : |(k:ℝ) - x| ≤ 1) :
    3/40 * exp (-3) * exp x ≤ √(k:ℝ) * (x^k / k.factorial) := by
  have hx' : 0 < x := by linarith
  have hlo : x ≤ (k:ℝ)+1 := by linarith [(abs_le.mp hk).1]
  have hhi : (k:ℝ) ≤ x+1 := by linarith [(abs_le.mp hk).2]
  have hk' : 1 ≤ k := by exact_mod_cast (by linarith : (1:ℝ) ≤ k)
  have hpow : (k:ℝ)^k ≤ exp 2 * x^k := by
    have he : (k:ℝ) ≤ exp (1/x) * x := by
      apply hhi.trans
      have h := mul_le_mul_of_nonneg_right (add_one_le_exp (1/x)) hx'.le
      rwa [add_mul,div_mul_cancel₀ _ hx'.ne',one_mul,add_comm] at h
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) he k).trans ?_
    rw [mul_pow,← exp_natCast_mul,mul_one_div]
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr ((div_le_iff₀ hx').mpr (by linarith))) (by positivity)
  have hb : 3/40 ≤ √(k:ℝ) * (exp (-(k:ℝ)) * ((k:ℝ)^k / k.factorial)) := by
    have h := Wigner.Strip.Endpoint.mode k hk'
    unfold Wigner.Strip.Endpoint.mass at h
    linarith
  calc
    _ = 3/40 * exp (x-3) := by rw [mul_assoc,← exp_add]; congr 2; ring
    _ ≤ 3/40 * exp ((k:ℝ)-2) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)
    _ ≤ (√(k:ℝ) * (exp (-(k:ℝ)) * ((k:ℝ)^k / k.factorial))) *
        exp ((k:ℝ)-2) := mul_le_mul_of_nonneg_right hb (exp_pos _).le
    _ ≤ (√(k:ℝ) * (exp (-(k:ℝ)) * ((exp 2 * x^k) / k.factorial))) *
        exp ((k:ℝ)-2) := by gcongr
    _ = _ := by
      have he : exp (-(k:ℝ)) * exp 2 * exp ((k:ℝ)-2) = 1 := by
        rw [← exp_add,← exp_add,show -(k:ℝ)+2+(k-2) = 0 by ring,exp_zero]
      calc
        _ = (exp (-(k:ℝ)) * exp 2 * exp ((k:ℝ)-2)) * (√(k:ℝ) * (x^k / k.factorial)) := by ring
        _ = _ := by rw [he,one_mul]

/-- The determinant scale is smaller than the leading squared cross
term. One power of L suffices to dominate the square root of k. -/
theorem poisson_gain_eventually {a c D H : ℝ} (ha : 1 ≤ a) (ha' : a ≤ 2)
    (hc : 0 < c) (_hD : 0 < D) (hH : 0 < H) :
    ∀ᶠ L : ℝ in atTop, ∀ k : ℕ, |(k:ℝ)-a*L| ≤ 1 →
      4 * (D*L*exp (-((2-a)-c)*L)) <
        H * exp ((-2+2*c)*L) * ((a*L)^k / k.factorial) := by
  have ht : Tendsto (fun L : ℝ => 4*D*(L^2*exp (-c*L))) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2:ℕ)) c hc).const_mul (4*D)
  filter_upwards [eventually_ge_atTop (3:ℝ), ht.eventually
    (gt_mem_nhds (show 0 < H * (3/40 * exp (-3)) by positivity))] with L hL hu
  intro k hk
  have hl : 0 < L := by linarith
  have hx : 2 ≤ a*L := by nlinarith
  have hsq : √(k:ℝ) ≤ L := by
    apply (sqrt_le_iff).mpr
    exact ⟨hl.le, by nlinarith [(abs_le.mp hk).2]⟩
  have hp := (poisson_near_mode hx hk).trans
    (mul_le_mul_of_nonneg_right hsq (show 0 ≤ (a*L)^k / k.factorial by
      have : 0 < a*L := by linarith
      positivity))
  change 4*D*(L^2*exp (-c*L)) < H * (3/40 * exp (-3)) at hu
  apply (mul_lt_mul_iff_right₀ hl).mp
  calc
    _ = (4*D*(L^2*exp (-c*L))) * exp (a*L) * exp ((-2+2*c)*L) := by
      rw [show -((2-a)-c)*L = -c*L+a*L+(-2+2*c)*L by ring, exp_add, exp_add]
      ring
    _ < H * (3/40 * exp (-3)) * exp (a*L) * exp ((-2+2*c)*L) := by gcongr
    _ = H * (3/40 * exp (-3) * exp (a*L)) * exp ((-2+2*c)*L) := by ring
    _ ≤ H * (L * ((a*L)^k / k.factorial)) * exp ((-2+2*c)*L) := by gcongr
    _ = _ := by ring

#print axioms poisson_near_mode
#print axioms poisson_gain_eventually
end Wigner.Oval.StripProfile
