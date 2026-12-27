module
public import WalkProduct

@[expose] public section

/-!
# Vertical coherent probes as Fourier samples
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team, bounded planar team's
walk.tex 99-105 and setup.tex 21-32 at d453a6b7. The Fourier convention
is Mathlib's, with Account 5's normalized Hermite vacuum.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Fock MeasureTheory FourierTransform Real
open scoped ComplexConjugate

def vertical (h ξ : ℝ) : ℂ := ↑(2 * π * h * ξ) * Complex.I

theorem vertical_pairing {h : ℝ} (hh : 0 < h) (f : WaveSpace) (ξ : ℝ) :
    inner ℂ (probe hh (vertical h ξ)) f =
      𝓕 (fun x : ℝ => f x * hermite h 0 x) ξ := by
  rw [probe, L2.inner_def, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards [disp_ae h (vertical h ξ) (hermiteLp hh 0),
    (hermite_memLp hh 0).coeFn_toLp] with x hx hv
  rw [RCLike.inner_apply, hx]
  simp only [vertical, Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_im,
    neg_zero, sub_zero, Complex.ofReal_re, Complex.ofReal_zero, zero_div,
    hermiteLp, hv, map_mul, hermite_real, ← Complex.exp_conj, map_div₀,
    Complex.conj_ofReal, Complex.conj_I, smul_eq_mul]
  have e : -Complex.I * ↑(2 * π * h * ξ) * (x : ℂ) / h =
      ↑(-2 * π * x * ξ) * Complex.I := by
    push_cast
    field_simp
  rw [e]
  ring

theorem disp_neg (h : ℝ) (c : ℂ) (f : WaveSpace) :
    disp h (-c) (disp h c f) = f := by
  rw [disp_mul, neg_add_cancel, show wedge (-c) c = 0 by simp [wedge]; ring]
  simp only [weylPhase, zero_div, Complex.ofReal_zero, neg_zero, zero_mul,
    Complex.exp_zero, one_smul, disp]
  exact parity_involutive h _ _ f

theorem vertical_zero {h : ℝ} (hh : 0 < h) (f : WaveSpace) (c : ℂ) (ξ : ℝ)
    (hz : inner ℂ (probe hh (c + vertical h ξ)) f = 0) :
    𝓕 (fun x : ℝ => disp h (-c) f x * hermite h 0 x) ξ = 0 := by
  rw [← vertical_pairing hh, ← (disp h c).inner_map_map, probe, disp_mul,
    show disp h c (disp h (-c) f) = f by simpa only [neg_neg] using disp_neg h (-c) f,
    inner_smul_left]
  unfold probe at hz
  rw [hz, mul_zero]

#print axioms vertical_pairing
#print axioms vertical_zero
end Wigner.Walk
