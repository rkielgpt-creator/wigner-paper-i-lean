module
public import OvalFlatGaussianWigner
public import OvalFlatTransfer

@[expose] public section

/-! Literal two-carrier Gaussian functions as physical waves and absolute
integrability of each cross-Wigner function. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Filter Set Topology Wigner.Fock

variable {h σ : ℝ}

theorem flatGaussian_memLp (hh : 0 < h) (x m : ℝ) :
    MemLp (flatGaussian h x m) 2 (volume : Measure ℝ) := by
  rw [memLp_two_iff_integrable_sq_norm (by unfold flatGaussian; fun_prop)]
  apply ((integrable_exp_neg_mul_sq (show 0 < 1/h by positivity)).comp_sub_right x).congr
  refine ae_of_all _ fun q => ?_
  change exp (-(1/h)*(q-x)^2) = ‖flatGaussian h x m q‖^2
  rw [flatGaussian,Complex.norm_exp,← exp_natCast_mul]
  congr 1
  have he : -((q:ℂ)-x)^2/(2*(h:ℂ)) + (m:ℂ)*((q:ℂ)-x)*Complex.I/h =
      ((-(q-x)^2/(2*h):ℝ):ℂ) + ((m*(q-x)/h:ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  rw [he]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
    Complex.I_im,Complex.ofReal_im]
  ring

def flatGaussianWave (h : ℝ) (hh : 0 < h) (x m : ℝ) : WaveSpace :=
  (flatGaussian_memLp hh x m).toLp _

theorem flatGaussianWave_wigner (hh : 0 < h) (x m n : ℝ) (z : ℂ) :
    wignerLp 1 (flatGaussianWave h hh x m) (flatGaussianWave h hh x n) z =
      wigner 1 (flatGaussian h x m) (flatGaussian h x n) z.re z.im := by
  rw [wignerLp]
  apply wigner_ae
  · exact (flatGaussian_memLp hh x m).coeFn_toLp
  · exact (flatGaussian_memLp hh x n).coeFn_toLp

private theorem flatGaussian_wigner_norm (hh : 0 < h) (x l d q p : ℝ) :
    ‖wigner 1 (flatGaussian h x (l+d)) (flatGaussian h x (l-d)) q p‖ =
    ‖(2*(π:ℂ))⁻¹ * (2*(√(π*h):ℂ))‖ *
      (exp (-(1/h)*(q-x)^2) * exp (-h*(p-l/h)^2)) := by
  have he : -((q:ℂ)-x)^2/h + 2*(d:ℂ)*((q:ℂ)-x)*Complex.I/h
      - ((l:ℂ)-(h:ℂ)*p)^2/h = ((-(q-x)^2/h:ℝ):ℂ) + ((2*d*(q-x)/h:ℝ):ℂ)*Complex.I
        - (((l-h*p)^2/h:ℝ):ℂ) := by push_cast; ring
  rw [flatGaussian_wigner hh,norm_mul,Complex.norm_exp,he,← exp_add]
  congr 2
  simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
    Complex.I_im,Complex.ofReal_im]
  field_simp
  ring

theorem integrable_flatGaussian_wigner (hσ : 0 < σ) (x l d : ℝ) :
    Integrable (fun z : ℂ =>
      wigner 1 (flatGaussian (σ^2) x (l+d)) (flatGaussian (σ^2) x (l-d)) z.re z.im) := by
  have hh := pow_pos hσ 2
  have hg := (integrable_exp_neg_mul_sq (show 0 < 1/σ^2 by positivity)).comp_sub_right x
  have hk := (integrable_exp_neg_mul_sq hh).comp_sub_right (l/σ^2)
  have hi := (hg.mul_prod hk).const_mul ‖(2*(π:ℂ))⁻¹ * (2*(√(π*σ^2):ℂ))‖
  rw [← Measure.volume_eq_prod] at hi
  have hm := Complex.volume_preserving_equiv_real_prod.integrable_comp_of_integrable hi
  apply hm.mono' _ (ae_of_all _ fun z => (flatGaussian_wigner_norm hh x l d z.re z.im).le)
  simp_rw [flatGaussian_wigner hh]
  fun_prop

theorem integrable_flatGaussianWave_wigner (hσ : 0 < σ) (x m n : ℝ) :
    Integrable (wignerLp 1 (flatGaussianWave (σ^2) (pow_pos hσ _) x m)
      (flatGaussianWave (σ^2) (pow_pos hσ _) x n)) := by
  have h := integrable_flatGaussian_wigner hσ x ((m+n)/2) ((m-n)/2)
  rw [show (m+n)/2 + (m-n)/2 = m by ring,show (m+n)/2 - (m-n)/2 = n by ring] at h
  exact h.congr (ae_of_all _ fun z => (flatGaussianWave_wigner (pow_pos hσ _) x m n z).symm)

#print axioms flatGaussian_memLp
#print axioms flatGaussianWave_wigner
#print axioms integrable_flatGaussian_wigner
#print axioms integrable_flatGaussianWave_wigner
end Wigner.Oval
