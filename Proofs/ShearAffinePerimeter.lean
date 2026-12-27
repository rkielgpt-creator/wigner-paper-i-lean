module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The quadratic shear of the disk and its affine perimeter

OUR-ADAPTATION. The oval and its parametrization come from the Astra 6.3
rigidity researcher's `research/planar-quadratic-shear-all-dilations.md`
(ad762bdcbb1f5a5fc67bc9b81f14acb0f9e21289). The comparison with the disk
is the last example in `expanded/MANUSCRIPT-ROADMAP.md`
(9c90b4245e8af24816822c76ab5a0419ef416c06).

The area calculation uses the real sections of the closed mask. The perimeter
calculation uses actual derivatives of the parametrization. A polynomial
factorization gives the quadratic coefficient and a uniform fourth-order
remainder. The Wigner upper bound and the spectral counting law are separate
analytic results.
-/

noncomputable section

open Real MeasureTheory Set

namespace Wigner.Shear

/-- The closed shear of the unit disk. -/
def oval (ε : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ^ 2 + (z.2 - ε * z.1 ^ 2) ^ 2 ≤ 1}

private theorem section_measure (ε x : ℝ) :
    volume (Prod.mk x ⁻¹' oval ε) =
      (Icc (-1 : ℝ) 1).indicator (fun u => ENNReal.ofReal (2 * √(1 - u ^ 2))) x := by
  by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · have hx' := (sq_le_one_iff_abs_le_one x).mpr (abs_le.mpr hx)
    have hs : Prod.mk x ⁻¹' oval ε =
        Icc (ε * x ^ 2 - √(1 - x ^ 2)) (ε * x ^ 2 + √(1 - x ^ 2)) := by
      ext y
      change x ^ 2 + (y - ε * x ^ 2) ^ 2 ≤ 1 ↔ _ ≤ y ∧ y ≤ _
      have hsq := Real.le_sqrt (abs_nonneg (y - ε * x ^ 2)) (sub_nonneg.mpr hx')
      rw [sq_abs, abs_le] at hsq
      constructor
      · intro h
        obtain ⟨hl, hu⟩ := hsq.mpr (by linarith)
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨hl, hu⟩
        have := hsq.mp ⟨by linarith, by linarith⟩
        linarith
    rw [hs, Real.volume_Icc, indicator_of_mem hx]
    congr 1
    ring
  · have hx' : ¬ x ^ 2 ≤ 1 := fun h => hx (abs_le.mp ((sq_le_one_iff_abs_le_one x).mp h))
    have hs : Prod.mk x ⁻¹' oval ε = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      change x ^ 2 + (y - ε * x ^ 2) ^ 2 ≤ 1 at hy
      exact hx' (le_trans (le_add_of_nonneg_right (sq_nonneg _)) hy)
    rw [hs, measure_empty, indicator_of_notMem hx]

/-- Area is independent of the shear, even outside the convex range. -/
theorem volume_oval (ε : ℝ) : volume (oval ε) = ENNReal.ofReal π := by
  have hm : MeasurableSet (oval ε) := by
    apply measurableSet_le <;> fun_prop
  have hc : Continuous (fun x : ℝ => 2 * √(1 - x ^ 2)) := by fun_prop
  have hi : IntegrableOn (fun x : ℝ => 2 * √(1 - x ^ 2)) (Icc (-1) 1) volume :=
    hc.integrableOn_Icc
  have hn : 0 ≤ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] (fun x => 2 * √(1 - x ^ 2)) :=
    ae_of_all _ (fun x => by dsimp; positivity)
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  simp_rw [section_measure]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal hi hn,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq]
  congr 1
  ring

/-- The vertical coordinate of the parametrization with horizontal coordinate `cos t`. -/
def height (ε t : ℝ) : ℝ := sin t + ε * cos t ^ 2

theorem on_level (ε t : ℝ) : cos t ^ 2 + (height ε t - ε * cos t ^ 2) ^ 2 = 1 := by
  rw [height, add_sub_cancel_right, add_comm, sin_sq_add_cos_sq]

/-- Determinant of velocity and acceleration. -/
def curvatureDet (ε t : ℝ) : ℝ :=
  deriv cos t * deriv (deriv (height ε)) t - deriv (height ε) t * deriv (deriv cos) t

private theorem height_deriv (ε : ℝ) :
    deriv (height ε) = fun t => cos t - 2 * ε * cos t * sin t := by
  funext t
  have hd := (hasDerivAt_sin t).add (((hasDerivAt_cos t).pow 2).const_mul ε)
  refine hd.deriv.trans ?_
  norm_num
  ring

theorem curvatureDet_eq (ε t : ℝ) : curvatureDet ε t = 1 - 2 * ε * sin t ^ 3 := by
  have hd := (hasDerivAt_cos t).sub
    (((hasDerivAt_cos t).const_mul (2 * ε)).mul (hasDerivAt_sin t))
  have hcos : deriv cos = -sin := by funext u; exact deriv_cos
  have hd' : deriv (fun u => cos u - 2 * ε * cos u * sin u) t =
      -sin t - (2 * ε * -sin t * sin t + 2 * ε * cos t * cos t) := hd.deriv
  rw [curvatureDet, height_deriv, hcos, (hasDerivAt_sin t).neg.deriv, hd']
  simp only [Pi.neg_apply]
  linarith only [sin_sq_add_cos_sq t]

private theorem perturbation_bound (ε t : ℝ) : |2 * ε * sin t ^ 3| ≤ 2 * |ε| := by
  rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _))

theorem curvatureDet_pos {ε : ℝ} (hε : |ε| < 1 / 2) (t : ℝ) : 0 < curvatureDet ε t := by
  rw [curvatureDet_eq]
  linarith [(le_abs_self _).trans (perturbation_bound ε t)]

/-- Affine length in the angular parametrization, in the positive curvature range. -/
def affinePerimeter (ε : ℝ) : ℝ :=
  ∫ t in 0..2 * π, (curvatureDet ε t) ^ ((1 : ℝ) / 3)

theorem affinePerimeter_eq (ε : ℝ) :
    affinePerimeter ε = ∫ t in 0..2 * π, (1 - 2 * ε * sin t ^ 3) ^ ((1 : ℝ) / 3) := by
  simp only [affinePerimeter, curvatureDet_eq]

/-- Third-order Taylor polynomial for the cube root of `1 - x`. -/
private def cubic (x : ℝ) : ℝ := 1 - x / 3 - x ^ 2 / 9 - 5 * x ^ 3 / 81

/-- Factoring in the cube root variable avoids any estimate of higher derivatives. -/
private theorem cubic_bounds {x y : ℝ} (h : y ^ 3 = 1 - x) (hy : 0 ≤ y) :
    cubic x - x ^ 4 ≤ y ∧ y ≤ cubic x := by
  have hx : x = 1 - y ^ 3 := by linarith
  rw [hx]
  constructor
  · apply sub_nonneg.mp
    rw [show y - (cubic (1 - y ^ 3) - (1 - y ^ 3) ^ 4) =
      (y - 1) ^ 4 * (81 * y ^ 8 + 324 * y ^ 7 + 810 * y ^ 6 + 1291 * y ^ 5 +
        1519 * y ^ 4 + 1246 * y ^ 3 + 734 * y ^ 2 + 245 * y + 41) / 81 by
      unfold cubic
      ring]
    positivity
  · apply sub_nonneg.mp
    rw [show cubic (1 - y ^ 3) - y =
      (y - 1) ^ 4 * (5 * y ^ 5 + 20 * y ^ 4 + 50 * y ^ 3 + 76 * y ^ 2 + 79 * y + 40) / 81 by
      unfold cubic
      ring]
    positivity

private theorem integrand_bounds {ε : ℝ} (hε : |ε| < 1 / 2) (t : ℝ) :
    cubic (2 * ε * sin t ^ 3) - 16 * ε ^ 4 ≤ (curvatureDet ε t) ^ ((1 : ℝ) / 3) ∧
    (curvatureDet ε t) ^ ((1 : ℝ) / 3) ≤ cubic (2 * ε * sin t ^ 3) := by
  have hp := curvatureDet_pos hε t
  have hr : ((curvatureDet ε t) ^ ((1 : ℝ) / 3)) ^ 3 = 1 - 2 * ε * sin t ^ 3 := by
    rw [← curvatureDet_eq]
    simpa only [one_div, Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow hp.le (by decide : (3 : ℕ) ≠ 0))
  obtain ⟨h1, h2⟩ := cubic_bounds hr (Real.rpow_pos_of_pos hp _).le
  refine ⟨(sub_le_sub_left ?_ _).trans h1, h2⟩
  calc
    _ = |2 * ε * sin t ^ 3| ^ 4 := (Even.pow_abs (by decide : Even 4) _).symm
    _ ≤ (2 * |ε|) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (perturbation_bound ε t) _
    _ = 16 * ε ^ 4 := by rw [mul_pow, Even.pow_abs (by decide : Even 4)]; ring

private theorem sin_sixth :
    (∫ t in 0..2 * π, sin t ^ 6) = 5 * π / 8 := by
  rw [integral_sin_pow 4, integral_sin_pow 2, integral_sin_sq]
  norm_num
  ring

private theorem sin_ninth :
    (∫ t in 0..2 * π, sin t ^ 9) = 0 := by
  rw [integral_sin_pow 7, integral_sin_pow 5, integral_sin_pow 3, integral_sin_pow_three]
  norm_num

private theorem integral_cubic (ε : ℝ) :
    (∫ t in 0..2 * π, cubic (2 * ε * sin t ^ 3)) = 2 * π * (1 - 5 * ε ^ 2 / 36) := by
  have h3 : (∫ t in 0..2 * π, sin t ^ 3) = 0 := by
    rw [integral_sin_pow_three]
    norm_num
  calc
    _ = ∫ t in 0..2 * π, 1 - (2 * ε / 3) * sin t ^ 3 -
        (4 * ε ^ 2 / 9) * sin t ^ 6 - (40 * ε ^ 3 / 81) * sin t ^ 9 := by
      apply intervalIntegral.integral_congr
      intro t _
      unfold cubic
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub,
        intervalIntegral.integral_sub, intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, h3, sin_sixth, sin_ninth, smul_eq_mul]
      · ring
      all_goals apply Continuous.intervalIntegrable; fun_prop

/-- The normalized affine perimeter is `1 - 5 ε² / 36` up to an explicit
nonpositive fourth-order remainder, uniformly for `|ε| < 1/2`. -/
theorem normalized_perimeter_bounds {ε : ℝ} (hε : |ε| < 1 / 2) :
    1 - 5 * ε ^ 2 / 36 - 16 * ε ^ 4 ≤ affinePerimeter ε / (2 * π) ∧
    affinePerimeter ε / (2 * π) ≤ 1 - 5 * ε ^ 2 / 36 := by
  have hp : 0 < 2 * π := by positivity
  have hc : Continuous (fun t => cubic (2 * ε * sin t ^ 3)) := by unfold cubic; fun_prop
  have hd : Continuous (fun t => (curvatureDet ε t) ^ ((1 : ℝ) / 3)) := by
    simp only [curvatureDet_eq]
    apply Continuous.rpow_const (by fun_prop)
    intro t
    exact Or.inr (by norm_num)
  have hl : Continuous (fun t => cubic (2 * ε * sin t ^ 3) - 16 * ε ^ 4) :=
    hc.sub continuous_const
  have hlower := intervalIntegral.integral_mono_on (μ := volume) hp.le
    (hl.intervalIntegrable _ _) (hd.intervalIntegrable _ _) (fun t _ => (integrand_bounds hε t).1)
  have hupper := intervalIntegral.integral_mono_on (μ := volume) hp.le
    (hd.intervalIntegrable _ _) (hc.intervalIntegrable _ _) (fun t _ => (integrand_bounds hε t).2)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_cubic, intervalIntegral.integral_const, smul_eq_mul] at hlower
  rw [integral_cubic] at hupper
  rw [affinePerimeter, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · linarith only [hlower]
  · linarith only [hupper]

/-- Every nontrivial shear in this positive curvature range has strictly
smaller affine perimeter than the disk of the same area. -/
theorem affinePerimeter_lt_circle {ε : ℝ} (hne : ε ≠ 0) (hε : |ε| < 1 / 2) :
    affinePerimeter ε < 2 * π := by
  have h := (normalized_perimeter_bounds hε).2
  have hlt : affinePerimeter ε / (2 * π) < 1 := by linarith [sq_pos_of_ne_zero hne]
  exact (div_lt_one (by positivity : 0 < 2 * π)).mp hlt

/-- The zero-shear case realizes equality. -/
theorem affinePerimeter_zero : affinePerimeter 0 = 2 * π := by
  rw [affinePerimeter_eq]
  simp

/-- The integral in the counting coefficient, stated without geometric shorthand. -/
theorem shear_integral_lt_circle {ε : ℝ} (hne : ε ≠ 0) (hε : |ε| < 1 / 2) :
    (∫ t in 0..2 * π, (1 - 2 * ε * sin t ^ 3) ^ ((1 : ℝ) / 3)) < 2 * π := by
  rw [← affinePerimeter_eq]
  exact affinePerimeter_lt_circle hne hε

#print axioms volume_oval
#print axioms on_level
#print axioms curvatureDet_eq
#print axioms curvatureDet_pos
#print axioms affinePerimeter_eq
#print axioms normalized_perimeter_bounds
#print axioms affinePerimeter_lt_circle
#print axioms affinePerimeter_zero
#print axioms shear_integral_lt_circle

end Wigner.Shear
