module
public import PhysicalMehler
public import IntegratedMehler
public import RealEndpoint

@[expose] public section

noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Set

def high (k : ℕ) (S : Set ℂ) : ℝ :=
  1 - ∫ z in S, (cross (k:ℝ)⁻¹ z k k).re

def disk : Set ℂ := Metric.closedBall 0 2

def highConstant : ℝ := 1 + volume.real disk + 1/(2*π)

theorem high_bound (k : ℕ) (hk : 1 ≤ k) {S : Set ℂ} (hs : S ⊆ disk) :
    high k S ≤ highConstant * √(k:ℝ) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hs1 := Real.one_le_sqrt.mpr hk1
  let w := fun z : ℂ => cross (k:ℝ)⁻¹ z k k
  let s := √(k:ℝ)
  have sp : 0 < s := by unfold s; positivity
  have sq : s^2 = k := Real.sq_sqrt hk0.le
  have hL : (∫ z : ℂ, ‖w z‖ ^ 2) = s^2 / (2*π) := by
    rw [sq, cross_L2 (inv_pos.mpr hk0)]
    field_simp
  have hint : Integrable (fun z => ‖w z‖ ^ 2) := by
    by_contra hn
    rw [integral_undef hn] at hL
    exact (show 0 < s^2 / (2*π) by positivity).ne hL
  have hlt : (∫ z in S, ‖w z‖ ^ 2) ≤ s^2 / (2*π) :=
    (setIntegral_le_integral hint (Eventually.of_forall (fun _ => sq_nonneg _))).trans hL.le
  have hw : IntegrableOn (fun z => (w z).re) S := by
    have hc : Continuous w := cross_continuous _ _ _
    exact ((Complex.continuous_re.comp hc).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:ℂ) 2)).mono_set hs
  have hd : volume disk ≠ ⊤ := measure_closedBall_lt_top.ne
  have hc : IntegrableOn (fun _ : ℂ => s) S := (integrableOn_const hd).mono_set hs
  have hineq (z : ℂ) : -(w z).re ≤ s + ‖w z‖^2 / s := by
    apply le_trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
    rw [← sub_le_iff_le_add', le_div_iff₀ sp]
    nlinarith [sq_nonneg (‖w z‖ - s), mul_nonneg (norm_nonneg (w z)) sp.le]
  have hh := integral_mono hw.neg (hc.add (hint.integrableOn.div_const s)) hineq
  change (∫ z in S, -(w z).re) ≤ ∫ z in S, s + ‖w z‖ ^ 2 / s at hh
  rw [integral_neg, integral_add hc (hint.integrableOn.div_const _),
    setIntegral_const, smul_eq_mul, integral_div] at hh
  have hv := mul_le_mul_of_nonneg_right (measureReal_mono hs hd) sp.le
  have hu := div_le_div_of_nonneg_right hlt sp.le
  rw [show s^2/(2*π)/s = 1/(2*π)*s by field_simp] at hu
  change 1 - (∫ z in S, (w z).re) ≤ (1 + volume.real disk + 1/(2*π))*s
  change 1 ≤ s at hs1
  linarith

def physicalEntry (h : ℝ) (n m : ℕ) (z : ℂ) :=
  wigner h (hermite h n) (hermite h m) z.re z.im

theorem physicalEntry_eq {h : ℝ} (hh : 0 < h) (n m : ℕ) (z : ℂ) :
    physicalEntry h n m z = cross h z n m := by
  rw [physicalEntry, wigner_eq_cross hh, coordinate_re_im]

theorem physical_L2 {h : ℝ} (hh : 0 < h) (n m : ℕ) :
    (∫ z : ℂ, ‖physicalEntry h n m z‖ ^ 2) = 1 / (2*π*h) := by
  simp only [physicalEntry_eq hh, cross_L2 hh]

theorem physical_high_bound (k : ℕ) (hk : 1 ≤ k) {S : Set ℂ} (hs : S ⊆ disk) :
    1 - (∫ z in S, (physicalEntry (k:ℝ)⁻¹ k k z).re) ≤ highConstant * √(k:ℝ) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  simp only [physicalEntry_eq (inv_pos.mpr hk')]
  exact high_bound k hk hs

#print axioms physical_L2
#print axioms physical_high_bound
end Wigner.Fock

