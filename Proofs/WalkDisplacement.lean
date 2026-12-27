module
public import WalkWeylDefs

@[expose] public section

/-!
# The Weyl product and parity covariance on WaveSpace

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's setup.tex 21-31 and walk.tex 59-66 at cb87dfbe. We use Account 5's
modulated reflection on complex L² and its almost-everywhere formula.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Fock MeasureTheory

private theorem reflect_ae (q : ℝ) {f g : ℝ → ℂ} (he : f =ᵐ[volume] g) :
    ∀ᵐ x : ℝ, f (q - x) = g (q - x) :=
  (Measure.measurePreserving_sub_left volume q).quasiMeasurePreserving.ae_eq_comp he

private theorem translate_ae (q : ℝ) {f g : ℝ → ℂ} (he : f =ᵐ[volume] g) :
    ∀ᵐ x : ℝ, f (x - q) = g (x - q) :=
  (measurePreserving_sub_right volume q).quasiMeasurePreserving.ae_eq_comp he

private theorem parity_exp_ae (h : ℝ) (z : ℂ) (f : WaveSpace) :
    ⇑(parity h z f) =ᵐ[volume] fun x =>
      Complex.exp (2 * Complex.I * z.im * ((x : ℂ) - z.re) / h) * f (2 * z.re - x) := by
  filter_upwards [parity_ae h z.re z.im f] with x hx
  rw [parity, hx, parityWave, Fock.oscillation, ← Complex.exp_conj, map_mul, map_neg,
    Complex.conj_ofReal, Complex.conj_I]
  congr 2
  push_cast
  ring

/-- The displacement translates the wave by q and modulates it at the midpoint. -/
theorem disp_ae (h : ℝ) (a : ℂ) (f : WaveSpace) :
    ⇑(disp h a f) =ᵐ[volume] fun x =>
      Complex.exp (Complex.I * a.im * ((x : ℂ) - a.re / 2) / h) * f (x - a.re) := by
  change ⇑(parity h (a / 2) (parity h 0 f)) =ᵐ[volume] _
  filter_upwards [parity_exp_ae h (a / 2) (parity h 0 f),
    reflect_ae (2 * (a / 2).re) (parity_exp_ae h 0 f)] with x hx hy
  rw [hx, hy]
  simp only [Complex.zero_re, Complex.zero_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.ofReal_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, one_mul]
  rw [show 0 - (2 * (a.re / 2) - x) = x - a.re by ring]
  congr 2
  push_cast
  ring

/-- The signed area of the triangle gives the phase in the Weyl product. -/
theorem disp_mul (h : ℝ) (a b : ℂ) (f : WaveSpace) :
    disp h a (disp h b f) = weylPhase h (wedge a b / 2) • disp h (a + b) f := by
  apply Lp.ext
  filter_upwards [disp_ae h a (disp h b f), translate_ae a.re (disp_ae h b f),
    Lp.coeFn_smul (weylPhase h (wedge a b / 2)) (disp h (a + b) f),
    disp_ae h (a + b) f] with x hx hy hs hz
  rw [hx, hy, hs, Pi.smul_apply, smul_eq_mul, hz, weylPhase, wedge, Complex.add_re,
    Complex.add_im, sub_sub, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Intertwining form of displaced parity covariance, with no choice of representatives. -/
theorem parity_conj (h : ℝ) (a z : ℂ) (f : WaveSpace) :
    parity h z (disp h a f) = disp h a (parity h (z - a) f) := by
  apply Lp.ext
  filter_upwards [parity_exp_ae h z (disp h a f), reflect_ae (2 * z.re) (disp_ae h a f),
    disp_ae h a (parity h (z - a) f), translate_ae a.re (parity_exp_ae h (z - a) f)]
    with x hx hy hu hv
  rw [hx, hy, hu, hv, Complex.sub_re, Complex.sub_im,
    show 2 * (z.re - a.re) - (x - a.re) = 2 * z.re - x - a.re by ring,
    ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  ring

#print axioms disp_ae
#print axioms disp_mul
#print axioms parity_conj
end Wigner.Walk
