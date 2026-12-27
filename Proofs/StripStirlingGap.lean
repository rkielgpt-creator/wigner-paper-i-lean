module
public import StripProfileGain
public import StripPoissonGap

@[expose] public section

/-!
# The exponential separation in the two-mode test

The frequency difference k−j cancels the Fourier loss at j in the
leading term. In the error term there is an extra factor with exponent
−s(k−2j), bounded above by one uniformly in the allowed range of j.
-/
noncomputable section
namespace Wigner.Oval.StripProfile
open Real Filter Topology Wigner.Strip.Generic

private def principal (s c A m L : ℝ) (k : ℕ) : ℝ :=
  TestMask.prefactor k * gammaDensity k L * (A/m^2) * exp (-s*k) * exp (c*L)

private theorem principal_sq (s c A m : ℝ) {L : ℝ} (hL : 0 < L) (k : ℕ) :
    principal s c A m L k ^ 2 =
      (A/m^2)^2 * exp ((-2+2*c)*L) * ((2*exp (-2*s)*L)^k / k.factorial) := by
  have he : (exp (-s*k))^2 = exp (-2*s)^k := by
    rw [sq, ← exp_add, ← exp_natCast_mul]
    congr 1
    ring
  have hc : exp ((-2+2*c)*L) = exp (-L)^2 * exp (c*L)^2 := by
    rw [sq,sq,← exp_add,← exp_add,← exp_add]
    congr 1
    ring
  have hp : TestMask.prefactor k ^ 2 = 2^k / (k.factorial:ℝ) := by
    rw [TestMask.prefactor, div_pow, pow_right_comm, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by positivity)]
  have hg : gammaDensity k L ^ 2 = exp (-L)^2 * L^k := by
    rw [gammaDensity,mul_pow,rpow_div_two_eq_sqrt _ hL.le,rpow_natCast,
      pow_right_comm (√L),sq_sqrt hL.le]
  rw [principal,mul_pow,mul_pow,mul_pow,mul_pow,hp,hg,he,hc,
    mul_pow (2*exp (-2*s)),mul_pow (2:ℝ)]
  ring

private theorem principal_le {s c A C m L : ℝ} {k j : ℕ} (hs : 0 < s)
    (hC : 0 < C) (hm : 0 < m) (hL : 0 < L)
    (he : C/m^2 ≤ A*exp (c*L)) (hj : 2*(j:ℝ) ≤ k) :
    let v := exp (-s*((k-j:ℕ):ℝ)) / m^2
    principal s c A m L k ≤
      TestMask.prefactor k * (4*v*gammaDensity k L*(A*exp (c*L)/exp (s*j)/2) -
        C*v^2*gammaDensity k L) := by
  intro v
  have hkj : j ≤ k := by exact_mod_cast (show (j:ℝ) ≤ k by linarith [Nat.cast_nonneg (α:=ℝ) j])
  have hv : v * exp (s*j) ≤ 1/m^2 := by
    unfold v
    rw [Nat.cast_sub hkj, div_mul_eq_mul_div, ← exp_add]
    exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr
      (by linarith [mul_le_mul_of_nonneg_left hj hs.le])) (by positivity)
  have herr : C*v ≤ A*exp (c*L)/exp (s*j) := by
    rw [le_div_iff₀ (exp_pos _),mul_assoc]
    apply (mul_le_mul_of_nonneg_left hv hC.le).trans
    rw [mul_one_div]; exact he
  have hmain : v / exp (s*j) = exp (-s*k) / m^2 := by
    unfold v
    rw [Nat.cast_sub hkj, div_right_comm, ← exp_sub]
    congr 2
    ring
  have hp : 0 ≤ TestMask.prefactor k := by unfold TestMask.prefactor; positivity
  have hg : 0 ≤ gammaDensity k L := by unfold gammaDensity; positivity
  have hv' : 0 ≤ v := by unfold v; positivity
  calc
    _ = TestMask.prefactor k * (v*gammaDensity k L*(A*exp (c*L)/exp (s*j))) := by
      unfold principal
      rw [← show v / exp (s*j) * m^2 = exp (-s*k) by
        rw [hmain, div_mul_cancel₀ _ (by positivity)]]
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hp
      linarith only [mul_le_mul_of_nonneg_left herr (mul_nonneg hv' hg)]

theorem stirlingGap {s : ℝ} (hs : 0 < s) (hs' : s ≤ log 2 / 2) : StirlingGap s := by
  intro c A C D m hc _ hA hC hD hm
  let a := 2*exp (-2*s)
  have ha : 1 ≤ a := by
    unfold a
    rw [show -2*s = -(2*s) by ring, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _),
      one_mul,← log_le_log_iff (exp_pos _) (by norm_num), log_exp]
    linarith
  have ha' : a ≤ 2 := by
    unfold a
    exact mul_le_of_le_one_right (by norm_num) (exp_le_one_iff.mpr (by linarith))
  have hlarge : Tendsto (fun L : ℝ => A * exp (c*L)) atTop atTop :=
    (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)).const_mul_atTop hA
  filter_upwards [eventually_ge_atTop (2:ℝ), hlarge.eventually (eventually_ge_atTop (C/m^2)),
    poisson_gain_eventually ha ha' hc hD (show 0 < (A/m^2)^2 by positivity)]
    with L hL hbig hgain
  intro k j hk hj
  have hl : 0 < L := by linarith
  have hjk : 2*(j:ℝ) ≤ k := by
    change |(k:ℝ)-a*L| ≤ 1 at hk
    nlinarith [(abs_le.mp hk).1]
  apply lt_of_lt_of_le _ (principal_le hs hC hm hl hbig hjk)
  have hp : 0 ≤ principal s c A m L k := by
    unfold principal TestMask.prefactor gammaDensity
    positivity
  apply (sq_lt_sq₀ (by positivity) hp).mp
  rw [mul_pow, sq_sqrt (by positivity), principal_sq _ _ _ _ hl,
    show 2*(1-exp (-2*s)) = 2-a by unfold a; ring, show (2:ℝ)^2 = 4 by norm_num]
  exact hgain k hk

#print axioms stirlingGap
end Wigner.Oval.StripProfile
