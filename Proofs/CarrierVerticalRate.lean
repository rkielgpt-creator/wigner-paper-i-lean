module
public import HalfplaneCarrierIndex

@[expose] public section

/-!
# Vertical-line carrier rates

Paper I, Theorem 3.2. Taking the logarithm before passing to the limit
avoids any growth assumptions on the entire extension.
-/

noncomputable section
open scoped ComplexConjugate Topology
open Flandrin Filter
namespace Wigner.NegativeCorrection

def verticalCarrier (F : ℂ → ℂ) (x L a b : ℝ) : ℂ :=
  normalizedCarrier F x (↑(L+a) : ℂ) (↑(L+b) : ℂ)

def verticalProfile (F : ℂ → ℂ) (x t : ℝ) : ℝ :=
  (F ((x : ℂ) + (t : ℂ) * Complex.I)).re - (F (x : ℂ)).re

variable {F : ℂ → ℂ} {k : ℕ}

private theorem eventually_shift_pos (a : ℝ) : ∀ᶠ L : ℝ in atTop, 0 < L + a := by
  filter_upwards [eventually_gt_atTop (-a)] with L hL using by linarith

theorem verticalCarrier_ne_zero (hr : ∀ t : ℝ, (F t).im = 0) (x a b : ℝ) :
    ∀ᶠ L in atTop, verticalCarrier F x L a b ≠ 0 := by
  filter_upwards [eventually_shift_pos a, eventually_shift_pos b] with L ha hb
  exact normalizedCarrier_ne_zero hr x ha hb

theorem verticalCarrier_swap (hF : Differentiable ℂ F)
    (hr : ∀ t : ℝ, (F t).im = 0) (x a b : ℝ) :
    ∀ᶠ L in atTop, verticalCarrier F x L b a = conj (verticalCarrier F x L a b) :=
  Eventually.of_forall fun _ => normalizedCarrier_swap hF hr x _ _

theorem verticalCarrier_index {ι : Type*} [Fintype ι] (hF : Differentiable ℂ F)
    (hr : ∀ t : ℝ, (F t).im = 0)
    (hk : IndexLE (subgraphForm (fun q : ℝ => (F q).re)) k)
    (x : ℝ) (pts : ι → ℝ) :
    ∀ᶠ L in atTop, AtMostNegSquares k (fun i j => verticalCarrier F x L (pts i) (pts j)) := by
  have hp : ∀ᶠ L : ℝ in atTop, ∀ i, 0 < L + pts i :=
    eventually_all.mpr fun i => eventually_shift_pos _
  filter_upwards [hp] with L hL
  exact normalizedCarrier_index hF hr hk x (fun i => (↑(L + pts i) : ℂ)) hL

theorem log_normalizedCarrier_real (hr : ∀ t : ℝ, (F t).im = 0)
    (x : ℝ) {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    Real.log ‖normalizedCarrier F x m n‖ =
      (m+n) * verticalProfile F x ((m-n)/2) +
      (Real.log (2*m/(m+n)) + Real.log (2*n/(m+n))) / 2 := by
  have h (a : ℝ) :
      (carrierPolar F x (a : ℂ) (conj (a : ℂ))).re =
        Real.exp (2*a*(F x).re) / (2*a) := by
    rw [carrier_diagonal hr x, Complex.ofReal_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  have he : ‖carrierPolar F x m (conj (n : ℂ))‖ =
      Real.exp ((m+n) * (F (x + (↑((m-n)/2) : ℂ) * Complex.I)).re) / (m+n) := by
    unfold carrierPolar
    rw [Complex.conj_ofReal, norm_div, Complex.norm_exp, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (add_pos hm hn),
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    push_cast
    rfl
  rw [normalizedCarrier, norm_div, he, h m, h n, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
    Real.log_sqrt (by positivity)]
  repeat rw [Real.log_div (by positivity) (by positivity)]
  simp only [Real.log_exp, verticalProfile]
  ring

/-- The logarithmic growth rate along simultaneous real translations. -/
theorem verticalCarrier_rate (hr : ∀ t : ℝ, (F t).im = 0) (x a b : ℝ) :
    Tendsto (fun L : ℝ => (2 * L)⁻¹ * Real.log ‖verticalCarrier F x L a b‖)
      atTop (𝓝 (verticalProfile F x ((a-b)/2))) := by
  have h2 : Tendsto (fun L : ℝ => 2 * L) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hs : Tendsto (fun L : ℝ => (L+a) + (L+b)) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (a+b) h2).congr fun L => by ring
  have hlog (c : ℝ) : Tendsto (fun L : ℝ =>
      Real.log (1 + c / ((L+a) + (L+b)))) atTop (𝓝 0) := by
    simpa only [add_zero, Real.log_one] using
      (((tendsto_const_nhds (x := c)).div_atTop hs).const_add 1).log (by norm_num)
  have hfrac : Tendsto (fun L : ℝ => 1 + (a+b)/(2*L)) atTop (𝓝 1) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x := a+b)).div_atTop h2).const_add 1
  have ht := (hfrac.mul_const (verticalProfile F x ((a-b)/2))).add
    ((((hlog (a-b)).add (hlog (b-a))).div_const 2).div_atTop h2)
  rw [one_mul, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_shift_pos a, eventually_shift_pos b,
    eventually_gt_atTop (0 : ℝ)] with L ha hb hL
  have hd : 0 < L+a + (L+b) := add_pos ha hb
  have hm : 1 + (a-b)/(L+a + (L+b)) = 2*(L+a)/(L+a + (L+b)) := by field_simp; ring
  have hn : 1 + (b-a)/(L+a + (L+b)) = 2*(L+b)/(L+a + (L+b)) := by field_simp; ring
  rw [verticalCarrier, log_normalizedCarrier_real hr x ha hb, hm, hn,
    show (L+a)-(L+b) = a-b by ring]
  field_simp
  ring

#print axioms verticalCarrier_ne_zero
#print axioms verticalCarrier_swap
#print axioms verticalCarrier_index
#print axioms log_normalizedCarrier_real
#print axioms verticalCarrier_rate
end Wigner.NegativeCorrection
