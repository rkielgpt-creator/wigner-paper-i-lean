module
public import WignerCenterCoreAstra

@[expose] public section
/-! Exact Fourier resolution of a mixed complex Gaussian with a
uniformly integrable envelope. -/
noncomputable section
namespace Flandrin.OpposingCenter.Pure
open MeasureTheory Real GaussianFourier OpposingCutoff OpposingCutoff.Small
open scoped RealInnerProductSpace ComplexConjugate

def width (k d : ℝ) : ℂ := (k:ℂ) - d*Complex.I
def fourierWeight (k d : ℝ) (z : Four) : ℂ :=
  ((π:ℂ)/ (width k d)⁻¹)⁻¹ ^ 2 *
    Complex.exp (-(width k d)⁻¹ * (↑‖z‖:ℂ)^2)
def major (k H : ℝ) (z : Four) : ℝ :=
  (π*k)⁻¹ ^ 2 * Real.exp (-(k/(k^2+H^2))*‖z‖^2)

theorem width_sq (k d : ℝ) : Complex.normSq (width k d) = k^2+d^2 := by
  simp [Complex.normSq_apply,width,sq]

theorem width_pos {k : ℝ} (hk : 0 < k) (d : ℝ) : 0 < (width k d).re := by
  rw [width, gaussian_re]; exact hk

theorem width_ne {k : ℝ} (hk : 0 < k) (d : ℝ) : width k d ≠ 0 := by
  have ht := width_pos hk d
  intro he; rw [he] at ht; simp at ht

theorem fourier_bound {k H d : ℝ} (hk : 0 < k) (hd : |d| ≤ H) (z : Four) :
    ‖fourierWeight k d z‖ ≤ major k H z := by
  unfold fourierWeight major
  rw [norm_mul,norm_pow,norm_inv,div_inv_eq_mul,norm_mul,Complex.norm_of_nonneg pi_pos.le,
    Complex.norm_exp,← Complex.ofReal_pow, Complex.mul_re,Complex.neg_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero, Complex.inv_re,width_sq]
  have h : (width k d).re = k := gaussian_re k d
  rw [h]
  have h₁ : k ≤ ‖width k d‖ := h.ge.trans (Complex.re_le_norm _)
  have h₂ : d^2 ≤ H^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg d) hd 2
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ 2) ?_ (by positivity) (by positivity)
  · exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left h₁ pi_pos.le)
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (div_le_div_of_nonneg_left hk.le (by positivity) (add_le_add_right h₂ _)))
      (sq_nonneg _))

theorem major_nonneg (k H : ℝ) (z : Four) : 0 ≤ major k H z := by unfold major; positivity

theorem major_integrable {k : ℝ} (hk : 0 < k) (H : ℝ) :
    Integrable (major k H) (volume : Measure Four) := by
  have hr : 0 < k/(k^2+H^2) := by positivity
  have hi := (gaussian_integrable hr 0 (0 : Four)).norm
  simp only [norm_gaussian] at hi
  exact hi.const_mul ((π*k)⁻¹^2)

theorem fourier_identity {k : ℝ} (hk : 0 < k) (d : ℝ) (u : Four) :
    (∫ z : Four, fourierWeight k d z * wave (2*⟪z,u⟫)) = chirp k d u := by
  have hd : 0 < ((width k d)⁻¹).re := by
    rw [Complex.inv_re,width_sq, width, gaussian_re]; positivity
  have he (z : Four) :
      fourierWeight k d z * wave (2*⟪z,u⟫) =
      ((π:ℂ)/(width k d)⁻¹)⁻¹ ^ 2 *
      Complex.exp (-(width k d)⁻¹ * (↑‖z‖:ℂ)^2 + (2*Complex.I)*↑⟪u,z⟫) := by
    rw [fourierWeight,wave, mul_assoc,← Complex.exp_add, real_inner_comm z u]
    push_cast
    congr 2; ring
  simp_rw [he]
  rw [integral_const_mul,integral_cexp_neg_mul_sq_norm_add hd,four_dim,
      show (↑(4:ℕ)/2:ℂ) = (2:ℂ) by norm_num, Complex.cpow_ofNat, inv_pow,inv_mul_cancel_left₀]
  · unfold chirp
    apply congrArg Complex.exp
    rw [mul_pow,Complex.I_sq]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,width]; ring
  · exact pow_ne_zero 2 (div_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)
      (inv_ne_zero (width_ne hk d)))

abbrev Aux := Four × Four × Four

def polarWeight (k d : ℝ) (z : Aux) : ℂ :=
  fourierWeight k d z.1 * (fourierWeight 1 0 z.2.1 * fourierWeight 1 0 z.2.2)

def polarMajor (k H : ℝ) (z : Aux) : ℝ :=
  major k H z.1 * (major 1 0 z.2.1 * major 1 0 z.2.2)

theorem polar_integrable {k : ℝ} (hk : 0 < k) (H : ℝ) :
    Integrable (polarMajor k H) (volume : Measure Aux) :=
  (major_integrable hk H).mul_prod
    ((major_integrable zero_lt_one 0).mul_prod (major_integrable zero_lt_one 0))

theorem polar_nonneg (k H : ℝ) (z : Aux) : 0 ≤ polarMajor k H z :=
  mul_nonneg (major_nonneg _ _ _) (mul_nonneg (major_nonneg _ _ _) (major_nonneg _ _ _))

theorem polar_bound {k H d : ℝ} (hk : 0 < k) (hd : |d| ≤ H) (z : Aux) :
    ‖polarWeight k d z‖ ≤ polarMajor k H z := by
  unfold polarWeight polarMajor
  rw [norm_mul,norm_mul]
  have h := fourier_bound zero_lt_one (abs_zero (α:=ℝ)).le
  exact mul_le_mul (fourier_bound hk hd _) (mul_le_mul (h _) (h _) (norm_nonneg _)
    (major_nonneg _ _ _)) (by positivity) (major_nonneg _ _ _)

theorem polar_identity {k : ℝ} (hk : 0 < k) (d : ℝ) (u v w : Four) :
    (∫ z : Aux, polarWeight k d z * wave (2*(⟪z.1,u⟫+⟪z.2.1,v⟫+⟪z.2.2,w⟫))) =
    chirp k d u * chirp 1 0 v * chirp 1 0 w := by
  let f (k d : ℝ) (x z : Four) := fourierWeight k d z * wave (2*⟪z,x⟫)
  have h (z : Aux) : polarWeight k d z * wave (2*(⟪z.1,u⟫+⟪z.2.1,v⟫+⟪z.2.2,w⟫)) =
      f k d u z.1 * (f 1 0 v z.2.1 * f 1 0 w z.2.2) := by
    unfold f polarWeight
    rw [mul_add,mul_add,wave_add,wave_add]
    ring
  simp_rw [h]
  rw [Measure.volume_eq_prod, integral_prod_mul (f k d u) (fun z : Four × Four => f 1 0 v z.1 * f 1 0 w z.2),
    Measure.volume_eq_prod (α:=Four) (β:=Four),integral_prod_mul (f 1 0 v) (f 1 0 w)]
  unfold f
  rw [fourier_identity hk,fourier_identity zero_lt_one,fourier_identity zero_lt_one,mul_assoc]
end Flandrin.OpposingCenter.Pure
