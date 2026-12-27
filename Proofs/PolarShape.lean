module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import HighDiagonal

@[expose] public section

/-! Entries over the actual radial subset of the complex plane. -/
noncomputable section
namespace Wigner.Strip.Endpoint
open Real MeasureTheory Filter Set Wigner.Fock

def shape (k : ℕ) := {z : ℂ | ‖z‖ ≤ radius k z.arg}

theorem shape_measurable (k : ℕ) : MeasurableSet (shape k) := by
  apply measurableSet_le measurable_norm
  exact (show Continuous (radius k) by unfold radius; fun_prop).measurable.comp Complex.measurable_arg

theorem rad {k : ℕ} (hk : 1 ≤ k) (hs : (k:ℝ) * amplitude k ≤ 1/16) (t : ℝ) :
    0 ≤ radius k t ∧ radius k t ≤ 2 := by
  have ha := amplitude_pos hk
  have hd : amplitude k ≤ 1/16 := by
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  unfold radius
  constructor
  · nlinarith [neg_one_le_cos (k*t)]
  · nlinarith [cos_le_one (k*t)]

theorem shape_sub {k : ℕ} (hk : 1 ≤ k) (hs : (k:ℝ) * amplitude k ≤ 1/16) :
    shape k ⊆ disk := by
  intro z hz
  rw [disk, Metric.mem_closedBall, dist_zero_right]
  exact le_trans hz (rad hk hs z.arg).2

def point (r t : ℝ) : ℂ := Complex.polarCoord.symm (r,t)

private theorem angle (k : ℕ) (f : ℂ → ℝ) : Function.Periodic
    (fun t => ∫ r in (0:ℝ)..radius k t, r * f (point r t)) (2*π) := by
  intro t
  have hr : radius k (t + 2*π) = radius k t := by
    unfold radius
    rw [mul_add, cos_add_nat_mul_two_pi]
  simp only [hr, point, Complex.polarCoord_symm_apply, cos_add_two_pi, sin_add_two_pi]

theorem shape_integral {k : ℕ} (hk : 1 ≤ k) (hs : (k:ℝ) * amplitude k ≤ 1/16)
    {f : ℂ → ℝ} (hf : Continuous f) :
    (∫ z in shape k, f z) = ∫ t in 0..2*π, ∫ r in 0..radius k t, r * f (point r t) := by
  let D := Ioi (0:ℝ) ×ˢ Ioo (-π) π
  let S := {p : ℝ × ℝ | p.1 ≤ radius k p.2}
  let G := fun p : ℝ × ℝ => p.1 * f (point p.1 p.2)
  have hc : Continuous G := by
    have ha : Continuous (fun p : ℝ × ℝ => point p.1 p.2) := by
      simp only [point, Complex.polarCoord_symm_apply]
      fun_prop
    exact continuous_fst.mul (hf.comp ha)
  have hm : MeasurableSet S := by
    apply measurableSet_le measurable_fst
    exact ((show Continuous (radius k) by unfold radius; fun_prop).comp continuous_snd).measurable
  have hint : IntegrableOn (S.indicator G) D (volume.prod volume) := by
    rw [integrableOn_indicator_iff hm.nullMeasurableSet]
    apply (hc.continuousOn.integrableOn_compact
      ((isCompact_Icc (a:=(0:ℝ)) (b:=2)).prod (isCompact_Icc (a:= -π) (b:=π)))).mono_set
    intro p hp
    exact ⟨⟨le_of_lt hp.2.1, le_trans hp.1 (rad hk hs _).2⟩, Ioo_subset_Icc_self hp.2.2⟩
  rw [← integral_indicator (shape_measurable k), ← Complex.integral_comp_polarCoord_symm,
    _root_.polarCoord_target, Measure.volume_eq_prod]
  have he : EqOn (fun p : ℝ × ℝ => p.1 • (shape k).indicator f (Complex.polarCoord.symm p))
      (S.indicator G) D := by
    intro p hp
    have hi : Complex.polarCoord.symm p ∈ shape k ↔ p ∈ S := by
      have h := Complex.polarCoord.right_inv (show p ∈ Complex.polarCoord.target by
        rw [Complex.polarCoord_target]; exact hp)
      rw [Complex.polarCoord_apply] at h
      change ‖Complex.polarCoord.symm p‖ ≤ radius k (Complex.polarCoord.symm p).arg ↔
        p.1 ≤ radius k p.2
      rw [show ‖Complex.polarCoord.symm p‖ = p.1 from congrArg Prod.fst h,
        show (Complex.polarCoord.symm p).arg = p.2 from congrArg Prod.snd h]
    simp only [indicator, hi, smul_eq_mul, G, point, Prod.mk.eta]
    split <;> simp
  have heq := (angle k f).intervalIntegral_add_eq (-π) 0
  rw [show -π+2*π=π by ring, zero_add] at heq
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) he,
    ← Measure.prod_restrict, ← heq, intervalIntegral.integral_of_le (by linarith [pi_pos]),
    integral_Ioc_eq_integral_Ioo]
  unfold IntegrableOn D at hint
  rw [← Measure.prod_restrict] at hint
  rw [integral_prod_symm _ hint]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t _
  dsimp only
  rw [intervalIntegral.integral_of_le (rad hk hs t).1, ← Ioi_inter_Iic,
    ← setIntegral_indicator measurableSet_Iic]
  rfl

def entry (k n m : ℕ) (z : ℂ) := (physicalEntry (k:ℝ)⁻¹ n m z).re

theorem entry_cont {k : ℕ} (hk : 1 ≤ k) (n m : ℕ) : Continuous (entry k n m) := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  unfold entry
  simp only [physicalEntry_eq (inv_pos.mpr hp)]
  exact Complex.continuous_re.comp (cross_continuous _ _ _)

theorem entry_radial {k : ℕ} (hk : 1 ≤ k) (r t : ℝ) (m : ℕ) :
    r * entry k 0 m (point r t) =
      ((k:ℝ)*√((2*(k:ℝ))^m/m.factorial)/π) *
      (cos (m*t) * (exp (-(k:ℝ)*r^2) * r^(m+1))) := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have hz : (point r t).re = r*cos t ∧ (point r t).im = r*sin t := by
    simp only [point, Complex.polarCoord_symm_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul, add_zero, sub_zero, zero_add, mul_one, and_self]
  unfold entry physicalEntry
  rw [hz.1, hz.2, physical_vacuum_polar (inv_pos.mpr hp), div_inv_eq_mul, div_inv_eq_mul,
    Real.sqrt_div (by positivity)]
  have he : √((2*(k:ℝ))^m) = (√(2*(k:ℝ)))^m := by
    rw [← Real.sqrt_sq (show 0 ≤ (√(2*(k:ℝ)))^m by positivity),
      ← pow_mul, mul_comm m, pow_mul, Real.sq_sqrt (by positivity)]
  rw [he, show -r^2 * (k:ℝ) = -(k:ℝ)*r^2 by ring, mul_pow, pow_succ]
  field_simp
  ring

open intervalIntegral

theorem zero_radial {k : ℕ} (hk : 1 ≤ k) (t b : ℝ) :
    (∫ r in (0:ℝ)..b, r * entry k 0 0 (point r t)) = (1 - exp (-(k:ℝ)*b^2))/(2*π) := by
  simp only [entry_radial hk, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, sqrt_one,
    mul_one, Nat.cast_zero, zero_mul, cos_zero, one_mul, zero_add, pow_one]
  let F := fun x : ℝ => (1 - exp (-(k:ℝ)*x^2))/(2*π)
  have hd (x : ℝ) : HasDerivAt F ((k:ℝ) / π * (exp (-(k:ℝ)*x^2) * x)) x := by
    unfold F
    convert (((((hasDerivAt_id' x).pow 2).const_mul (-(k:ℝ))).exp).const_sub 1).div_const (2*π) using 1
    norm_num
    ring
  rw [integral_eq_sub_of_hasDerivAt (f:=F) (fun x _ => hd x)
    ((show Continuous _ by fun_prop).intervalIntegrable _ _)]
  simp [F]

theorem vacuum_identification {k : ℕ} (hk : 1 ≤ k) (hs : (k:ℝ)*amplitude k ≤ 1/16) :
    1 - (∫ z in shape k, entry k 0 0 z) = vacuum k := by
  rw [shape_integral hk hs (entry_cont hk 0 0)]
  simp only [zero_radial hk]
  have hc : Continuous fun t => exp (-(k:ℝ) * (radius k t)^2) := by
    unfold radius
    fun_prop
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul]
  unfold vacuum
  field_simp
  ring

theorem cos_cancel {k : ℕ} (hk : 1 ≤ k) : (∫ t in 0..2*π, cos (k*t)) = 0 := by
  have h0 : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hsin : sin ((k:ℝ)*(2*π)) = 0 := by
    convert sin_nat_mul_pi (2*k) using 2
    push_cast
    ring
  rw [integral_comp_mul_left cos h0, integral_cos, hsin, mul_zero, sin_zero, sub_zero, smul_zero]

theorem cross_identification {k : ℕ} (hk : 1 ≤ k) (hs : (k:ℝ)*amplitude k ≤ 1/16) :
    (∫ z in shape k, entry k 0 k z) = cross k := by
  rw [shape_integral hk hs (entry_cont hk 0 k)]
  have hw : Continuous (weight k) := by unfold weight; fun_prop
  let A := (k:ℝ)*√((2*(k:ℝ))^k/k.factorial)/π
  let B := ∫ r in (0:ℝ)..1, weight k r
  have he (t : ℝ) :
      (∫ r in 0..radius k t, r * entry k 0 k (point r t)) =
      A * (cos (k*t)*B + projection k t) := by
    simp only [entry_radial hk, intervalIntegral.integral_const_mul]
    unfold projection
    rw [← mul_add]
    unfold B
    rw [integral_add_adjacent_intervals (hw.intervalIntegrable _ _) (hw.intervalIntegrable _ _)]
    rfl
  have hp : Continuous (projection k) := by
    have hi := continuous_primitive (μ:=volume) (fun a b => hw.intervalIntegrable a b) 1
    unfold projection
    exact (show Continuous (fun t : ℝ => cos (k*t)) by fun_prop).mul
      (hi.comp (show Continuous (radius k) by unfold radius; fun_prop))
  simp only [he]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((show Continuous (fun t : ℝ => cos (k*t)*B) by fun_prop).intervalIntegrable _ _)
    (hp.intervalIntegrable _ _), intervalIntegral.integral_mul_const, cos_cancel hk, zero_mul, zero_add]
  unfold A cross meanProjection
  ring

theorem actual_minor :
    ∀ᶠ k : ℕ in atTop, ∃ x y : ℝ, 0 < x^2+y^2 ∧
      x^2+y^2 < x^2*(∫ z in shape k, entry k 0 0 z) +
        2*x*y*(∫ z in shape k, entry k 0 k z) + y^2*(∫ z in shape k, entry k k k z) := by
  have hC : 0 ≤ highConstant := by unfold highConstant; positivity
  filter_upwards [small, eventually_ge_atTop 1, endpoint_eventually highConstant hC]
    with k hs hk ht
  let b := 1 - ∫ z in shape k, entry k k k z
  let u := -(∫ z in shape k, entry k 0 k z)
  have hb : b ≤ highConstant * √(k:ℝ) := physical_high_bound k hk (shape_sub hk hs)
  have hu : cross k ^ 2 ≤ u^2 + (0:ℝ)^2 := by
    unfold u
    rw [cross_identification hk hs]
    simp
  obtain ⟨x,y,z,_,hn⟩ := ht b u 0 hb hu
  unfold hermitianForm at hn
  rw [← vacuum_identification hk hs] at hn
  by_cases hneg : b < 0
  · refine ⟨0, 1, by norm_num, ?_⟩
    unfold b at hneg
    linarith
  have hpos : 0 < x^2+y^2 := by
    by_contra! hh
    have hx : x = 0 := by nlinarith [sq_nonneg y]
    rw [hx] at hn
    nlinarith [mul_nonneg (le_of_not_gt hneg) (add_nonneg (sq_nonneg y) (sq_nonneg z))]
  refine ⟨x,y,hpos,?_⟩
  have h := mul_nonneg (le_of_not_gt hneg) (sq_nonneg z)
  unfold u b at *
  linarith

#print axioms shape_integral
#print axioms vacuum_identification
#print axioms cross_identification
#print axioms actual_minor
end Wigner.Strip.Endpoint

