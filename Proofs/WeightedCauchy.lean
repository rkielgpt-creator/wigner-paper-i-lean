module
public import InteriorFormula
public import SemicircleCauchy

@[expose] public section

/-!
Connection between the actual Cauchy integral for an analytic chord factor
and the fixed-interval expression in bp:interior.
-/

noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real
open scoped Interval

variable {V : Set ℂ} {g : ℂ → ℂ} {a b : ℝ} {z : ℂ}

lemma real_segment_mem (hV : Convex ℝ V) (ha : (a : ℂ) ∈ V) (hb : (b : ℂ) ∈ V) :
    MapsTo Complex.ofReal [[a,b]] V := by
  have h : Convex ℝ (Complex.ofReal ⁻¹' V) := hV.linear_preimage Complex.ofRealCLM.toLinearMap
  exact h.ordConnected.uIcc_subset (x := a) ha (y := b) hb

lemma dd_continuousOn_segment (hV : Convex ℝ V) (hg : AnalyticOnNhd ℂ g V)
    (ha : (a : ℂ) ∈ V) (hb : (b : ℂ) ∈ V) (hz : z ∈ V) :
    ContinuousOn (fun u : ℝ => dd g z u) [[a,b]] := by
  apply cont_interval (E := ℝ) (a := 0) (b := 1) (F := fun u s => deriv g (seg z u s))
  have hc : Continuous (fun p : ℝ × ℝ => seg z p.1 p.2) := by
    unfold seg
    fun_prop
  exact hg.deriv.continuousOn.comp hc.continuousOn fun _ hp =>
    seg_mem hV hz (real_segment_mem hV ha hb hp.1) hp.2

/-- Return from the real segment to the fixed unit interval. The two powers
of the half-length come from the weight and the Jacobian. -/
theorem segment_correction (hab : a < b) (g : ℂ → ℂ) (z : ℂ) :
    (∫ u : ℝ in a..b, (↑(Real.sqrt ((u - a) * (b - u))) : ℂ) * dd g z u) =
      (((b : ℂ) - a) / 2) ^ 2 * correction g a b z := by
  let r := (b - a) / 2
  let m := (a + b) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr hab)
  have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
  let f (u : ℝ) := (↑(Real.sqrt ((u - a) * (b - u))) : ℂ) * dd g z u
  have hchange := intervalIntegral.integral_comp_mul_add (a := -1) (b := 1) f hr.ne' m
  rw [show r * (-1) + m = a by unfold r m; ring,
    show r * 1 + m = b by unfold r m; ring, Complex.real_smul, Complex.ofReal_inv] at hchange
  have hcomp (v : ℝ) : f (r * v + m) = r * (weight v * dd g z (point a b v)) := by
    have hs : (r * v + m - a) * (b - (r * v + m)) = r ^ 2 * (1 - v ^ 2) := by
      unfold r m
      ring
    have hp : ((r * v + m : ℝ) : ℂ) = point a b v := by
      unfold point r m
      push_cast
      ring
    unfold f weight
    rw [hs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le, Complex.ofReal_mul, hp, mul_assoc]
  simp_rw [hcomp, intervalIntegral.integral_const_mul] at hchange
  apply_fun (fun y => (r : ℂ) * y) at hchange
  rw [mul_inv_cancel_left₀ hr', ← mul_assoc, ← sq] at hchange
  rw [← hchange]
  unfold r correction
  push_cast
  rfl

#print axioms segment_correction

theorem weighted_segment_integrable (hV : Convex ℝ V) (hg : AnalyticOnNhd ℂ g V)
    (ha : (a : ℂ) ∈ V) (hb : (b : ℂ) ∈ V) (hi : 0 < z.im) :
    IntervalIntegrable (fun u : ℝ =>
      (↑(Real.sqrt ((u - a) * (b - u))) : ℂ) * g u / (z - u)) volume a b := by
  have hw : Continuous (fun u : ℝ => (↑(Real.sqrt ((u - a) * (b - u))) : ℂ)) := by fun_prop
  have hc : ContinuousOn (fun u : ℝ => g u) [[a,b]] :=
    hg.continuousOn.comp Complex.continuous_ofReal.continuousOn (real_segment_mem hV ha hb)
  have hn (u : ℝ) : z - u ≠ 0 :=
    sub_ne_zero.mpr (ne_of_apply_ne Complex.im (by simpa using hi.ne'))
  exact ((hw.continuousOn.mul hc).div (continuous_const.sub
    Complex.continuous_ofReal).continuousOn (fun u _ => hn u)).intervalIntegrable

#print axioms weighted_segment_integrable

/-- Cauchy representation on the upper half-plane portion of the convex
analyticity domain. Only analyticity on a neighborhood of V is needed. -/
theorem weighted_segment_cauchy (hV : Convex ℝ V) (hg : AnalyticOnNhd ℂ g V)
    (ha : (a : ℂ) ∈ V) (hb : (b : ℂ) ∈ V) (hab : a < b) (hz : z ∈ V) (hi : 0 < z.im) :
    (∫ u : ℝ in a..b, (↑(Real.sqrt ((u - a) * (b - u))) : ℂ) * g u / (z - u)) =
      (π : ℂ) * (halfHilbert g a b z - Complex.I * Complex.sqrt ((z - a) * (b - z)) * g z) := by
  let w (u : ℝ) := (↑(Real.sqrt ((u - a) * (b - u))) : ℂ)
  have hw : Continuous w := by unfold w; fun_prop
  have hne (u : ℝ) : z - u ≠ 0 :=
    sub_ne_zero.mpr (ne_of_apply_ne Complex.im (by simpa using hi.ne'))
  have hc : Continuous (fun u : ℝ => w u / (z - u)) :=
    hw.div (continuous_const.sub Complex.continuous_ofReal) hne
  have hd : ContinuousOn (fun u : ℝ => w u * dd g z u) [[a,b]] :=
    hw.continuousOn.mul (dd_continuousOn_segment hV hg ha hb hz)
  calc
    _ = ∫ u : ℝ in a..b, (w u / (z - u) * g z - w u * dd g z u) := by
      apply intervalIntegral.integral_congr
      intro u hu
      have h := dd_mul hg hV hz (real_segment_mem hV ha hb hu)
      change w u * g u / (z - u) = _
      field_simp [hne u]
      linear_combination -w u * h
    _ = _ := by
      rw [intervalIntegral.integral_sub ((hc.intervalIntegrable _ _).mul_const _)
        hd.intervalIntegrable, intervalIntegral.integral_mul_const]
      unfold w
      rw [Wigner.Fock.segment_cauchy hab hi, segment_correction hab, halfHilbert]
      have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      field_simp
      ring

#print axioms weighted_segment_cauchy

end Wigner.Strip.Interior
