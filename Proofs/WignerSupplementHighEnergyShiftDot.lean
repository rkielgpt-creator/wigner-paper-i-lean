module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-! Actual integration and square-root steps of the twice-differenced
high-energy estimate (5.3), Supplement Lemma 5.2.

The generator/IBP estimate produces the continuous majorant
`(max 1 (X * |h| * |k|))⁻¹`, with X = N δ³.  This module proves
its two integrations and both square roots, including zero shifts and
X=0, not the metaplectic generator or the earlier IBP identity. -/

open MeasureTheory Set
open scoped Interval

namespace Wigner.SupplementPV

noncomputable def shiftDecayDot (X α t : ℝ) : ℝ :=
  (1 + X * |t|)^(-α)

theorem shiftDecay_continuous_dot {X α : ℝ} (hX : 0 ≤ X) :
    Continuous (shiftDecayDot X α) := by
  unfold shiftDecayDot
  apply Continuous.rpow_const
  · fun_prop
  · intro t
    left
    have hn : 0 ≤ X * |t| := mul_nonneg hX (abs_nonneg _)
    linarith

private theorem even_integral_four_dot (f : ℝ → ℝ) (hf : Continuous f)
    (he : Function.Even f) :
    (∫ t in (-4:ℝ)..4, f t) = 2 * ∫ t in (0:ℝ)..4, f t := by
  have h := intervalIntegral.integral_comp_neg (f := f) (a := (0:ℝ)) (b := (4:ℝ))
  have heq : (fun x : ℝ => f (-x)) = f := funext he
  rw [heq, neg_zero] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-4) 0) (hf.intervalIntegrable 0 4), ← h]
  ring

/-- Finite-window integral with the *uniform* high-frequency decay retained.
The integrable endpoint at t=0 is treated in the open interval comparison,
which is legitimate for Lebesgue measure. -/
theorem shiftDecay_integral_dot {X α : ℝ} (hX : 0 ≤ X)
    (hα : 0 < α) (hα₁ : α < 1) :
    (∫ t in (-4:ℝ)..4, shiftDecayDot X α t)
      ≤ 2*(1/(1-α)+3)*(1+X)^(-α) := by
  let c : ℝ := (1+X)^(-α)
  have hc : 0 ≤ c := by
    dsimp [c]
    positivity
  let f := shiftDecayDot X α
  have hf : Continuous f := shiftDecay_continuous_dot hX
  have hsmall : (∫ t in (0:ℝ)..1, f t) ≤ c/(1-α) := by
    have hInt : IntervalIntegrable (fun t : ℝ => t^(-α:ℝ)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    calc
      _ ≤ ∫ t in (0:ℝ)..1, c*t^(-α:ℝ) := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
          (hf.intervalIntegrable 0 1) (hInt.const_mul c) ?_
        intro t ht
        have ht₀ : 0 < t := ht.1
        have hmul : 0 < (1+X)*t := by positivity
        have hb : (1+X)*t ≤ 1+X* |t| := by
          rw [abs_of_pos ht₀]
          nlinarith [ht.2]
        change (1+X* |t|)^(-α:ℝ) ≤ c*t^(-α:ℝ)
        calc
          _ ≤ ((1+X)*t)^(-α:ℝ) := Real.rpow_le_rpow_of_nonpos hmul hb (by linarith)
          _ = _ := Real.mul_rpow (by linarith) ht₀.le
      _ = c/(1-α) := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (a := (0:ℝ)) (b := (1:ℝ)) (r := -α) (Or.inl (by linarith))]
        rw [Real.one_rpow, Real.zero_rpow (by linarith : -α+1 ≠ 0), sub_zero]
        rw [show -α+1 = 1-α by ring]
        ring
  have hlarge : (∫ t in (1:ℝ)..4, f t) ≤ 3*c := by
    calc
      _ ≤ ∫ _ in (1:ℝ)..4, c := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          (hf.intervalIntegrable 1 4) (continuous_const.intervalIntegrable 1 4) ?_
        intro t ht
        have ht₀ : 0 ≤ t := by linarith [ht.1]
        have hb : 1+X ≤ 1+X* |t| := by
          rw [abs_of_nonneg ht₀]
          nlinarith [mul_nonneg hX (show 0 ≤ t-1 by linarith [ht.1])]
        exact Real.rpow_le_rpow_of_nonpos (by linarith) hb (by linarith)
      _ = 3*c := by rw [intervalIntegral.integral_const]; norm_num [smul_eq_mul]
  change (∫ t in (-4:ℝ)..4, f t) ≤ _
  rw [even_integral_four_dot f hf (by intro t; simp [f, shiftDecayDot]),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 1) (hf.intervalIntegrable 1 4)]
  calc
    _ ≤ 2*(c/(1-α)+3*c) := by linarith only [hsmall,hlarge]
    _ = _ := by dsimp [c]; ring

/-- Zero shifts are correctly bounded by 1; for a nonzero positive t this
is exactly `min 1 t⁻¹`. -/
noncomputable def vanDerCorputMajorantDot (t : ℝ) : ℝ :=
  (max 1 t)⁻¹

theorem vanDerCorputMajorant_zero_dot : vanDerCorputMajorantDot 0 = 1 := by
  norm_num [vanDerCorputMajorantDot]

theorem vanDerCorputMajorant_eq_min_dot {t : ℝ} (ht : 0 < t) :
    vanDerCorputMajorantDot t = min 1 t⁻¹ := by
  unfold vanDerCorputMajorantDot
  by_cases h : t ≤ 1
  · rw [max_eq_left h, inv_one, min_eq_left]
    simpa only [inv_one] using (inv_anti₀ ht h)
  · have h' : 1 ≤ t := le_of_not_ge h
    rw [max_eq_right h', min_eq_right]
    simpa only [inv_one] using (inv_anti₀ (by norm_num : (0:ℝ) < 1) h')

theorem vanDerCorputMajorant_continuous_dot :
    Continuous vanDerCorputMajorantDot := by
  unfold vanDerCorputMajorantDot
  have hc : Continuous (fun t : ℝ => max 1 t) := continuous_const.max continuous_id
  refine hc.inv₀ ?_
  intro t
  exact ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))

theorem vanDerCorputMajorant_nonneg_dot (t : ℝ) :
    0 ≤ vanDerCorputMajorantDot t := by
  unfold vanDerCorputMajorantDot
  exact inv_nonneg.mpr ((by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _))

/-- Scalar first interpolation, uniform also when t=0. -/
theorem vanDerCorputMajorant_decay_dot {t : ℝ} (ht : 0 ≤ t) :
    vanDerCorputMajorantDot t ≤ 2*(1+t)^(-1/2:ℝ) := by
  let m : ℝ := max 1 t
  have hm : 1 ≤ m := le_max_left _ _
  have ht' : t ≤ m := le_max_right _ _
  have hmpos : 0 < m := by linarith
  have h : 1+t ≤ 2*m := by linarith
  have hc : (2:ℝ)^(1/2:ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num : (1/2:ℝ) ≤ 1)
  calc
    vanDerCorputMajorantDot t = m^(-1:ℝ) := by rw [Real.rpow_neg_one]; rfl
    _ ≤ m^(-1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hm (by norm_num)
    _ = (2:ℝ)^(1/2:ℝ) * (2*m)^(-1/2:ℝ) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hmpos.le, ← mul_assoc,
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      norm_num
    _ ≤ 2*(1+t)^(-1/2:ℝ) := mul_le_mul hc
      (Real.rpow_le_rpow_of_nonpos (by linarith) h (by norm_num))
      (by positivity) (by norm_num)

noncomputable def firstShiftIntegralDot (X h : ℝ) : ℝ :=
  ∫ k in (-4:ℝ)..4, vanDerCorputMajorantDot (X* |h| * |k|)

theorem firstShiftIntegral_nonneg_dot (X h : ℝ) :
    0 ≤ firstShiftIntegralDot X h :=
  intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun k =>
    vanDerCorputMajorant_nonneg_dot _)

theorem firstShiftIntegral_continuous_dot (X : ℝ) :
    Continuous (firstShiftIntegralDot X) := by
  unfold firstShiftIntegralDot
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact vanDerCorputMajorant_continuous_dot.comp (by
    change Continuous (fun p : ℝ×ℝ => X* |p.1| * |p.2|)
    fun_prop)

private theorem firstShiftIntegral_compare_dot {A : ℝ} (hA : 0 ≤ A) :
    (∫ k in (-4:ℝ)..4, vanDerCorputMajorantDot (A * |k|))
      ≤ 2 * (∫ k in (-4:ℝ)..4, shiftDecayDot A (1/2) k) := by
  have c : Continuous (fun k : ℝ => A * |k|) := continuous_abs.const_mul A
  have cf : Continuous (fun k : ℝ => vanDerCorputMajorantDot (A * |k|)) :=
    vanDerCorputMajorant_continuous_dot.comp c
  have cg : Continuous (fun k : ℝ => 2 * shiftDecayDot A (1/2) k) :=
    (shiftDecay_continuous_dot hA).const_mul 2
  have hmono : (∫ k in (-4:ℝ)..4, vanDerCorputMajorantDot (A * |k|)) ≤
      (∫ k in (-4:ℝ)..4, (2:ℝ) * shiftDecayDot A (1/2) k) := by
    refine intervalIntegral.integral_mono_on (by norm_num) (cf.intervalIntegrable (-4) 4)
      (cg.intervalIntegrable (-4) 4) ?_
    intro k _
    have hp := vanDerCorputMajorant_decay_dot (t := A * |k|) (mul_nonneg hA (abs_nonneg k))
    rw [show (-1/2:ℝ) = -(1/2:ℝ) by ring] at hp
    change vanDerCorputMajorantDot (A * |k|) ≤ 2*(1+A * |k|)^(-(1/2):ℝ)
    exact hp
  calc
    _ ≤ _ := hmono
    _ = _ := intervalIntegral.integral_const_mul (2:ℝ) (shiftDecayDot A (1/2))

private theorem shiftDecay_half_integral_dot {A : ℝ} (hA : 0 ≤ A) :
    (∫ k in (-4:ℝ)..4, shiftDecayDot A (1/2) k) ≤ 10*(1+A)^(-(1/2):ℝ) := by
  have hb := shiftDecay_integral_dot hA (show (0:ℝ) < 1/2 by norm_num)
    (show (1/2:ℝ) < 1 by norm_num)
  rw [show (2*(1/(1-(1/2:ℝ))+3):ℝ) = 10 by norm_num] at hb
  exact hb

theorem firstShiftIntegral_bound_dot {X : ℝ} (hX : 0 ≤ X) (h : ℝ) :
    firstShiftIntegralDot X h ≤ 20 * shiftDecayDot X (1/2) h := by
  have hA : 0 ≤ X * |h| := mul_nonneg hX (abs_nonneg _)
  have h₁ : firstShiftIntegralDot X h ≤
      2 * (∫ k in (-4:ℝ)..4, shiftDecayDot (X * |h|) (1/2) k) :=
    firstShiftIntegral_compare_dot hA
  have h₂ := mul_le_mul_of_nonneg_left (shiftDecay_half_integral_dot hA)
    (show (0:ℝ) ≤ 2 by norm_num)
  refine h₁.trans (h₂.trans_eq ?_)
  unfold shiftDecayDot
  ring

private theorem sqrt_shiftDecay_dot {X : ℝ} (hX : 0 ≤ X) (h : ℝ) :
    √(shiftDecayDot X (1/2) h) = shiftDecayDot X (1/4) h := by
  unfold shiftDecayDot
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ 1 + X* |h|)]
  congr 1
  ring

noncomputable def twiceDifferencedScalarDot (X : ℝ) : ℝ :=
  √(∫ h in (-4:ℝ)..4, √(firstShiftIntegralDot X h))

/-- Actual final exponent of (5.3).  No growth factor from summing h,k
survives, and no limiting convention at h,k=0 is needed. -/
theorem twiceDifferencedScalar_bound_dot {X : ℝ} (hX : 0 ≤ X) :
    twiceDifferencedScalarDot X ≤
      √(√(20:ℝ)*(26/3))*(1+X)^(-1/8:ℝ) := by
  have hb : (∫ h in (-4:ℝ)..4, √(firstShiftIntegralDot X h))
      ≤ √(20:ℝ)*(26/3)*(1+X)^(-1/4:ℝ) := calc
    _ ≤ ∫ h in (-4:ℝ)..4, √(20:ℝ)*shiftDecayDot X (1/4) h := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((Real.continuous_sqrt.comp (firstShiftIntegral_continuous_dot X)).intervalIntegrable _ _)
        (((shiftDecay_continuous_dot hX).const_mul _).intervalIntegrable _ _) ?_
      intro h hh
      calc
        _ ≤ √(20*shiftDecayDot X (1/2) h) :=
          Real.sqrt_le_sqrt (firstShiftIntegral_bound_dot hX h)
        _ = _ := by rw [Real.sqrt_mul (by norm_num), sqrt_shiftDecay_dot hX h]
    _ = √(20:ℝ) * ∫ h in (-4:ℝ)..4, shiftDecayDot X (1/4) h :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ _ := by
      have h := shiftDecay_integral_dot hX (show (0:ℝ)<1/4 by norm_num)
        (show (1/4:ℝ)<1 by norm_num)
      calc
        _ ≤ √(20:ℝ)*(2*(1/(1-(1/4:ℝ))+3)*(1+X)^(-(1/4:ℝ))) :=
          mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
        _ = _ := by ring
  unfold twiceDifferencedScalarDot
  calc
    _ ≤ √(√(20:ℝ)*(26/3)*(1+X)^(-1/4:ℝ)) := Real.sqrt_le_sqrt hb
    _ = _ := by
      rw [Real.sqrt_mul (by positivity)]
      rw [Real.sqrt_eq_rpow ((1+X)^(-1/4:ℝ)), ← Real.rpow_mul (by positivity)]
      congr 1
      ring

#print axioms shiftDecay_continuous_dot
#print axioms shiftDecay_integral_dot
#print axioms vanDerCorputMajorant_zero_dot
#print axioms vanDerCorputMajorant_eq_min_dot
#print axioms vanDerCorputMajorant_continuous_dot
#print axioms vanDerCorputMajorant_nonneg_dot
#print axioms vanDerCorputMajorant_decay_dot
#print axioms firstShiftIntegral_nonneg_dot
#print axioms firstShiftIntegral_continuous_dot
#print axioms firstShiftIntegral_bound_dot
#print axioms twiceDifferencedScalar_bound_dot

end Wigner.SupplementPV

