module
public import FockSummation
public import AngularGain

@[expose] public section

/-!
# The full two-parameter Mehler series

The countable family is summed unconditionally on ℕ × ℕ.  Parseval in u
and an exponential series in v convert this sum into one shifted Gaussian.
The proof works for X positive, Y nonnegative, and XY < 1, which allows
one of the weights to exceed 1.
-/

noncomputable section
namespace Wigner.Fock

open Real MeasureTheory Wigner.Strip
open scoped ComplexConjugate

def envelope (X Y : ℝ) (w z : ℂ) : ℝ :=
  exp (-‖w‖ ^ 2 * pair X Y) *
    exp (-(X⁻¹-Y) * ‖z - (((1-Y)/(X⁻¹-Y) : ℝ) : ℂ) * w‖ ^ 2)

theorem column_sum {X Y : ℝ} (hX : 0 < X) (hXY : X*Y < 1) (w z : ℂ) :
    HasSum (fun m : ℕ =>
        Y ^ m / m.factorial * ‖column w m z‖ ^ 2 * exp (-X⁻¹ * ‖z‖ ^ 2))
      (envelope X Y w z) := by
  have h : HasSum (fun m : ℕ => (Y * ‖w-z‖ ^ 2) ^ m / m.factorial)
      (exp (Y * ‖w-z‖ ^ 2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  unfold envelope
  rw [← exp_add, ← complete_square hX hXY, exp_add, exp_add]
  apply ((h.mul_left (exp (-‖w‖ ^ 2 + 2 * (conj w * z).re))).mul_right
    (exp (-X⁻¹ * ‖z‖ ^ 2))).congr_fun
  intro m
  rw [column_norm_sq, mul_pow]
  ring

theorem circle_grid {X Y : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) (hXY : X*Y < 1)
    (w : ℂ) {r : ℝ} (hr : 0 < r) :
    HasSum (fun i : ℕ × ℕ =>
        (Y ^ i.2 / i.2.factorial * ‖coeff (column w i.2) i.1‖ ^ 2) *
        (r ^ (2*i.1) * exp (-X⁻¹ * r ^ 2)))
      (circleAverage (envelope X Y w) 0 r) := by
  let F := fun (m : ℕ) (z : ℂ) => Y ^ m / m.factorial * ‖column w m z‖ ^ 2 *
    exp (-X⁻¹ * ‖z‖ ^ 2)
  have hc (m : ℕ) : Continuous (F m) := by
    have hc' := (column_entire w m).continuous
    unfold F
    fun_prop
  have hs := hasSum_circle hc (show Continuous (envelope X Y w) by unfold envelope; fun_prop)
    (by intro m z; unfold F; positivity) (column_sum hX hXY w) r
  refine hasSum_grid (g := fun m => circleAverage (F m) 0 r) (by intro i; positivity) ?_ hs
  intro m
  have hF : circleAverage (F m) 0 r =
      (Y ^ m / m.factorial * exp (-X⁻¹ * r ^ 2)) *
      circleAverage (fun z => ‖column w m z‖ ^ 2) 0 r := by
    rw [← smul_eq_mul, ← circleAverage_fun_smul]
    apply circleAverage_congr_sphere
    intro z hz
    dsimp only [F]
    rw [mem_sphere_zero_iff_norm.mp hz, abs_of_pos hr, smul_eq_mul]
    ring
  rw [hF]
  apply ((circle_parseval (column_entire w m) hr).mul_left _).congr_fun
  intro n
  dsimp only
  ring

theorem mehler_series {X Y : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) (hXY : X*Y < 1) (w : ℂ) :
    HasSum (fun i : ℕ × ℕ =>
        X ^ i.1 * Y ^ i.2 * (‖coeff (column w i.2) i.1‖ ^ 2 *
          i.1.factorial / i.2.factorial))
      (exp (-‖w‖ ^ 2 * pair X Y) / (1-X*Y)) := by
  have hb := inv_sub_pos hX hXY
  have hd : 0 < 1-X*Y := sub_pos.mpr hXY
  have hi : (∫ z, envelope X Y w z) = exp (-‖w‖ ^ 2 * pair X Y) * (π / (X⁻¹-Y)) := by
    unfold envelope
    rw [integral_const_mul, translated_gaussian hb]
  have hg : 0 < ∫ z, envelope X Y w z := by rw [hi]; positivity
  have H := radial_sum (inv_pos.mpr hX) Prod.fst
    (fun i : ℕ × ℕ => Y ^ i.2 / i.2.factorial * ‖coeff (column w i.2) i.1‖ ^ 2)
    (by intro i; positivity) hg (fun _ hr => circle_grid hX hY hXY w hr)
  have hH := H.div_const (π * X)
  rw [hi, show exp (-‖w‖ ^ 2 * pair X Y) * (π / (X⁻¹-Y)) / (π * X) =
      exp (-‖w‖ ^ 2 * pair X Y) / (1-X*Y) by
      rw [show X⁻¹ - Y = (1-X*Y) / X by field_simp]
      field_simp] at hH
  apply hH.congr_fun
  intro i
  rw [inv_pow, inv_inv, pow_succ]
  field_simp
  ring

/-- Exact two-parameter identity with the full planar scaling. -/
theorem cross_mehler_series {X Y h : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) (hXY : X*Y < 1)
    (hh : 0 < h) (z : ℂ) :
    HasSum (fun i : ℕ × ℕ => X ^ i.1 * Y ^ i.2 * ‖cross h z i.1 i.2‖ ^ 2)
      (exp (-(2*‖z‖ ^ 2/h) * ((1-X)*(1-Y)/(1-X*Y))) / ((π*h)^2 * (1-X*Y))) := by
  have H := (mehler_series hX hY hXY (phase h z)).mul_left ((π*h)^2)⁻¹
  rw [phase_sq hh, show 2/h * ‖z‖^2 = 2*‖z‖^2/h by ring,
    show ((π*h)^2)⁻¹ * (exp (-(2*‖z‖ ^ 2/h) * pair X Y) / (1-X*Y)) =
      exp (-(2*‖z‖ ^ 2/h) * pair X Y) / ((π*h)^2 * (1-X*Y)) by simp only [div_eq_mul_inv, mul_inv_rev]; ring] at H
  apply H.congr_fun
  intro i
  rw [cross_sq]
  ring

#print axioms mehler_series
#print axioms cross_mehler_series

end Wigner.Fock
