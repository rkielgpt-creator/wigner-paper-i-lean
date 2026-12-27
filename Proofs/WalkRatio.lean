module
public import WalkGammaDef
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# Decay of the Gamma majorant for the planar walk

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 127-130 at bbef314e.
-/

noncomputable section
namespace Wigner.Walk
open MeasureTheory Real Set

/-- Apply Cauchy-Schwarz to the square roots of the two Euler integrands
for Γ(y) and Γ(y+1), then use the Gamma recurrence. -/
theorem gamma_half_step {y : ℝ} (hy : 0 < y) :
    Gamma (y + 1 / 2) ≤ √y * Gamma y := by
  let f (a t : ℝ) := √(exp (-t) * t ^ (a - 1))
  have hsq (a : ℝ) {t : ℝ} (ht : 0 < t) : f a t ^ 2 = exp (-t) * t ^ (a - 1) :=
    sq_sqrt (by positivity)
  have hmem {a : ℝ} (ha : 0 < a) :
      MemLp (f a) (ENNReal.ofReal 2) (volume.restrict (Ioi 0)) := by
    have hi := (GammaIntegral_convergent ha).integrable
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq
      (continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable)]
    refine hi.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hsq a ht).symm
  have hnorm {a : ℝ} (ha : 0 < a) : (∫ t in Ioi (0 : ℝ), f a t ^ 2) = Gamma a := by
    rw [Gamma_eq_integral ha]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ ht => hsq a ht
  have hy' : 0 < y + 1 := by positivity
  calc
    Gamma (y + 1 / 2) = ∫ t in Ioi (0 : ℝ), f y t * f (y + 1) t := by
      rw [Gamma_eq_integral (by positivity)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      change 0 < t at ht
      apply (sq_eq_sq₀ (by positivity) (by unfold f; positivity)).mp
      rw [mul_pow, mul_pow, hsq y ht, hsq (y + 1) ht, mul_mul_mul_comm,
        ← rpow_add ht, ← rpow_mul_natCast ht.le, ← sq]
      push_cast
      ring_nf
    _ ≤ √(Gamma y) * √(Gamma (y + 1)) := by
      have hpos (a : ℝ) : 0 ≤ᵐ[volume.restrict (Ioi 0)] f a :=
        ae_of_all _ fun _ => sqrt_nonneg _
      simpa only [rpow_two, ← sqrt_eq_rpow, hnorm hy, hnorm hy'] using
        integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
          (hpos y) (hpos (y + 1)) (hmem hy) (hmem hy')
    _ = √y * Gamma y := by
      rw [Gamma_add_one hy.ne', sqrt_mul hy.le, mul_left_comm,
        mul_self_sqrt (Gamma_pos_of_pos hy).le]

/-- Successive terms satisfy the manuscript's ratio estimate in a form
that also applies to zero majorants. -/
theorem gammaBound_ratio (n k : ℕ) :
    gammaBound n (k + 1) ≤
      (n : ℝ) * √((k : ℝ) + 2) / (2 * ((k : ℝ) + 1)) * gammaBound n k := by
  have hs : √(1 + (k : ℝ) / 2) = √((k : ℝ) + 2) / √2 := by
    rw [← sqrt_div (by positivity), show 1 + (k : ℝ) / 2 = (k + 2 : ℝ) / 2 by ring]
  unfold gammaBound
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ, add_div,
    ← add_assoc, rpow_add (by positivity), ← sqrt_eq_rpow]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (gamma_half_step (y := 1 + (k : ℝ) / 2) (by positivity)) (by positivity))
      (by positivity)).trans_eq ?_
  rw [hs]
  field_simp
  rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- From the first omitted index onward each majorant is at most half
the previous one. -/
theorem gammaBound_step (n k : ℕ) (hk : 2 * n ^ 2 + 2 ≤ k) :
    gammaBound n (k + 1) ≤ gammaBound n k / 2 := by
  have hk' : 2 * (n : ℝ) ^ 2 + 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have hs : (n : ℝ) * √((k : ℝ) + 2) ≤ (k : ℝ) + 1 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, sq_sqrt (by positivity)]
    have h : (n : ℝ) ^ 2 ≤ (k : ℝ) := by linarith
    exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (k : ℝ) + 2)).trans
      (by nlinarith)
  have hr : (n : ℝ) * √((k : ℝ) + 2) / (2 * ((k : ℝ) + 1)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hb : 0 ≤ gammaBound n k := by unfold gammaBound; positivity
  exact (gammaBound_ratio n k).trans ((mul_le_mul_of_nonneg_right hr hb).trans_eq (by ring))

#print axioms gamma_half_step
#print axioms gammaBound_ratio
#print axioms gammaBound_step
end Wigner.Walk
