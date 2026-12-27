module
public import CarrierRaw
public import CarrierGaussianDef
public import CarrierJump
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! Lemma 3.3. On the lower side of the real axis the Laplace integral
of the unnormalized Gaussian transform is a difference of two Cauchy
transforms. The proof applies on the whole strip between the poles. -/

noncomputable section
namespace Wigner.NegativeCorrection
open MeasureTheory Filter Set

variable {h : ℝ → ℂ} {z : ℂ}

private def laplacePhase (y : ℝ) (z : ℂ) : ℂ :=
  -(((y:ℂ)-z)^2 - 2*Complex.I*((y:ℂ)-z))

private lemma laplacePhase_re (y : ℝ) (z : ℂ) :
    (laplacePhase y z).re ≤ z.im * (z.im + 2) := by
  simp only [laplacePhase, Complex.neg_re,Complex.sub_re, sq, Complex.mul_re,
    Complex.mul_im,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
    Complex.I_im,Complex.re_ofNat,Complex.im_ofNat]
  nlinarith only [sq_nonneg (y-z.re)]

private lemma laplace_weight (y L : ℝ) (z : ℂ) :
    -(L:ℂ)*(((y:ℂ)-z)^2 - 2*Complex.I*((y:ℂ)-z)) = laplacePhase y z * L := by
  unfold laplacePhase
  ring

/-- Absolute convergence in both variables, with a product majorant. -/
theorem rawH_integrable_prod (hi : Integrable h) (hz : -2 < z.im) (hn : z.im < 0) :
    Integrable (fun p : ℝ × ℝ =>
      Complex.exp (-(p.1:ℂ)*(((p.2:ℂ)-z)^2 - 2*Complex.I*((p.2:ℂ)-z))) * h p.2)
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hd : z.im * (z.im+2) < 0 := mul_neg_of_neg_of_pos hn (by linarith)
  have hw : Integrable (fun L : ℝ => Real.exp (z.im * (z.im+2) * L))
      (volume.restrict (Ioi 0)) := integrableOn_exp_mul_Ioi hd 0
  have hc : Continuous (fun p : ℝ × ℝ =>
      Complex.exp (-(p.1:ℂ)*(((p.2:ℂ)-z)^2 - 2*Complex.I*((p.2:ℂ)-z)))) := by fun_prop
  refine (hw.mul_prod hi.norm).mono'
    (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable.comp_snd) ?_
  have hL : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi 0)).prod volume, 0 < p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hL] with p hp
  rw [norm_mul,Complex.norm_exp,laplace_weight,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (laplacePhase_re _ _) hp.le))
    (norm_nonneg _)

theorem rawH_integrable (hi : Integrable h) (hz : -2 < z.im) (hn : z.im < 0) :
    IntegrableOn (fun L => rawH h L z) (Ioi 0) :=
  (rawH_integrable_prod hi hz hn).integral_prod_left

private lemma laplace_partial_fractions (u v w : ℂ)
    (hu : u ≠ 0) (hv : v ≠ 0) (he : v = u - 2*Complex.I) :
    -1 / (-(u*v)) * w = (Complex.I / 2) * (w / u - w / v) := by
  have hh : Complex.I * (v-u) = 2 := by
    rw [he,sub_right_comm,sub_self,zero_sub,mul_neg,← mul_assoc,
      mul_comm Complex.I 2,mul_assoc,Complex.I_mul_I]
    ring
  calc
    _ = w / (u*v) := by rw [neg_div_neg_eq]; ring
    _ = (Complex.I / 2) * (v-u) * (w / (u*v)) := by
      rw [div_mul_eq_mul_div,hh]
      ring
    _ = _ := by field_simp

private lemma laplace_inner (hz : -2 < z.im) (hn : z.im < 0) (y : ℝ) (w : ℂ) :
    (∫ L : ℝ in Ioi 0, Complex.exp (-(L:ℂ)*(((y:ℂ)-z)^2 - 2*Complex.I*((y:ℂ)-z))) * w) =
      (Complex.I / 2) * (w / ((y:ℂ)-z) - w / ((y:ℂ)-(z+2*Complex.I))) := by
  have ha := (laplacePhase_re y z).trans_lt (mul_neg_of_neg_of_pos hn (by linarith))
  have hu : (y:ℂ)-z ≠ 0 := by
    intro he
    have hh := congrArg Complex.im he
    simp only [Complex.sub_im,Complex.ofReal_im,Complex.zero_im] at hh
    linarith
  have hv : (y:ℂ)-(z+2*Complex.I) ≠ 0 := by
    intro he
    have hh := congrArg Complex.im he
    simp only [Complex.sub_im,Complex.ofReal_im,Complex.zero_im,Complex.add_im,
      Complex.mul_im,Complex.I_re,Complex.I_im,Complex.re_ofNat,Complex.im_ofNat] at hh
    linarith
  have he : laplacePhase y z = -(((y:ℂ)-z)*((y:ℂ)-(z+2*Complex.I))) := by
    unfold laplacePhase
    ring
  simp_rw [laplace_weight]
  rw [integral_mul_const,integral_exp_mul_complex_Ioi ha,Complex.ofReal_zero,
    mul_zero,Complex.exp_zero,he]
  exact laplace_partial_fractions _ _ w hu hv (by ring)

/-- The formula holds throughout the open strip between the two poles. -/
theorem rawH_laplace_strip (hi : Integrable h) (hz : -2 < z.im) (hn : z.im < 0) :
    (∫ L : ℝ in Ioi 0, rawH h L z) =
      (Complex.I / 2) * (cauchyH h z - cauchyH h (z+2*Complex.I)) := by
  have hh : (z+2*Complex.I).im ≠ 0 := by
    simp only [Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.re_ofNat,Complex.im_ofNat]
    linarith
  unfold rawH cauchyH
  rw [integral_integral_swap (rawH_integrable_prod hi hz hn),
    ← integral_sub (cauchyH_integrable hi hn.ne) (cauchyH_integrable hi hh),
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y => laplace_inner hz hn y (h y))

theorem rawH_laplace (hi : Integrable h) (hz : -1 < z.im) (hn : z.im < 0) :
    (∫ L : ℝ in Set.Ioi 0, rawH h L z) =
      (Complex.I / 2) * (cauchyH h z - cauchyH h (z+2*Complex.I)) :=
  rawH_laplace_strip hi (by linarith) hn

/-- The same identity in the normalization of the paper, including the
factor from the Gaussian and the square-root weight of the Laplace integral. -/
theorem gaussianH_laplace (hi : Integrable h) (hz : -1 < z.im) (hn : z.im < 0) :
    (∫ L : ℝ in Ioi 0, gaussianH h L z / (Real.sqrt L : ℂ)) =
      (Complex.I / (2 * (Real.sqrt Real.pi : ℂ))) *
        (cauchyH h z - cauchyH h (z+2*Complex.I)) := by
  calc
    _ = (∫ L : ℝ in Ioi 0, (Real.sqrt Real.pi : ℂ)⁻¹ * rawH h L z) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro L hL
      have hpos : 0 < L := hL
      change (Real.sqrt (L/Real.pi) : ℂ) * rawH h L z / (Real.sqrt L : ℂ) = _
      rw [Real.sqrt_div hpos.le,Complex.ofReal_div]
      have hp : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hl : (Real.sqrt L : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
      field_simp
    _ = _ := by rw [integral_const_mul,rawH_laplace hi hz hn]; ring

#print axioms gaussianH_laplace
#print axioms rawH_integrable_prod
#print axioms rawH_integrable
#print axioms rawH_laplace_strip
#print axioms rawH_laplace
end Wigner.NegativeCorrection
