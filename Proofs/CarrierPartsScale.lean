module
public import CarrierPartsBound
public import CarrierPairingDef
public import CarrierTransfer

@[expose] public section

/-! Lemma 3.4. The subgraph integral of the explicit Gaussian cross
density at frequencies l+M and l-M gives the transformed primitive.
The prefactor and the change of coordinates are retained exactly. -/
noncomputable section
namespace Wigner.NegativeCorrection
open MeasureTheory Real Set Filter

variable {σ M a : ℝ}

private lemma scaled_gaussian_factor (ha : 0 < a) (hM : 0 < M) (hs : σ^2 = a/M)
    (x y : ℝ) :
    gaussianFactor (a*M) (x:ℂ) y =
      (exp (-((a*y-a*x)^2/σ^2)) : ℂ) *
      Complex.exp (2 * Complex.I * M * ((a*y-a*x:ℝ):ℂ)) := by
  rw [gaussianFactor,Complex.ofReal_exp,← Complex.exp_add,hs]
  congr 1
  push_cast
  have h : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have h' : (M:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
  field_simp
  ring

private lemma scaled_gaussian_constant (ha : 0 < a) (hM : 0 < M) (hσ : 0 < σ)
    (hs : σ^2 = a/M) :
    (√(a*M/π) : ℂ) * σ = (√π : ℂ) * a * (π:ℂ)⁻¹ := by
  have he : √(a*M/π) * σ = √π * a * π⁻¹ := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_sqrt (by positivity),hs,mul_pow,mul_pow,sq_sqrt pi_pos.le]
    field_simp
  exact_mod_cast he

private lemma scaled_momentum_integral (ha : 0 < a) (hM : 0 < M) (hσ : 0 < σ)
    (hs : σ^2 = a/M) (x y l b : ℝ) :
    (√(a*M/π) : ℂ) * (gaussianFactor (a*M) (x:ℂ) y * (momentG σ b l : ℂ)) =
      (√π : ℂ) * a * ∫ p in Iio b,
        (π:ℂ)⁻¹ * (exp (-((a*y-a*x)^2/σ^2) - σ^2*(p-l)^2) : ℂ) *
          Complex.exp (2 * Complex.I * M * ((a*y-a*x:ℝ):ℂ)) := by
  have he (p : ℝ) : (π:ℂ)⁻¹ * (exp (-((a*y-a*x)^2/σ^2) - σ^2*(p-l)^2) : ℂ) *
        Complex.exp (2 * Complex.I * M * ((a*y-a*x:ℝ):ℂ)) =
      ((π:ℂ)⁻¹ * gaussianFactor (a*M) (x:ℂ) y) * (exp (-(σ^2)*(p-l)^2) : ℂ) := by
    rw [scaled_gaussian_factor ha hM hs,sub_eq_add_neg (-(_ / _)),← neg_mul,exp_add,
      Complex.ofReal_mul]
    ring
  simp_rw [he]
  rw [integral_const_mul,integral_complex_ofReal,momentG,
    integral_Iic_eq_integral_Iio,Complex.ofReal_mul]
  rw [mul_left_comm (gaussianFactor _ _ _) (σ:ℂ),← mul_assoc,
    scaled_gaussian_constant ha hM hσ hs]
  ring

theorem gaussianH_momentG_scaled (f : ℝ → ℝ) (ha : 0 < a) (hM : 0 < M) (hσ : 0 < σ)
    (hs : σ^2 = a/M) (x l : ℝ) :
    gaussianH (fun y => (momentG σ (f (a*y)) l : ℂ)) (a*M) x =
      (√π:ℂ) * pairingG f σ M (a*x) l := by
  let J := fun q : ℝ => ∫ p in Iio (f q),
    (π:ℂ)⁻¹ * (exp (-((q-a*x)^2/σ^2) - σ^2*(p-l)^2) : ℂ) *
      Complex.exp (2 * Complex.I * M * ((q-a*x:ℝ):ℂ))
  calc
    _ = (√π:ℂ) * a * (∫ y : ℝ, J (a*y)) := by
      rw [gaussianH,← integral_const_mul,← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y =>
        scaled_momentum_integral ha hM hσ hs x y l (f (a*y)))
    _ = _ := by
      rw [Measure.integral_comp_mul_left J a,abs_of_pos (inv_pos.mpr ha),
        Complex.real_smul,Complex.ofReal_inv,mul_assoc,
        mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr ha.ne')]
      rfl

/-- The decay of the explicit subgraph integrals suffices for an entire
extension. The exponent is uniform in the spatial scale a. -/
theorem entire_of_pairingG_decay {f : ℝ → ℝ} (hf : Continuous f) {c : ℝ} (hc : 0 < c)
    (hdec : ∀ᶠ a : ℝ in atTop, ∀ᶠ M : ℝ in atTop, ∀ x l : ℝ, |x| ≤ 2*a → |l| ≤ M/2 →
      ‖pairingG f (√(a/M)) M x l‖ ≤ exp (-c*a*M)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ t : ℝ, F t = (f t : ℂ) := by
  apply entire_of_moment_decay hf hc
  filter_upwards [hdec,eventually_gt_atTop 0] with a ha hp
  filter_upwards [ha,eventually_gt_atTop 0] with M hM hm
  intro x hx
  have hσ : 0 < √(a/M) := by positivity
  have hu : Continuous (fun t : ℝ => f (a*t)) := hf.comp (continuous_const.mul continuous_id)
  refine gaussianH_heightMoment_bound hu hσ hm.le (mul_pos hp hm) (exp_pos _).le x ?_
  intro l hl
  rw [gaussianH_momentG_scaled f hp hm hσ (sq_sqrt (by positivity)),norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),← mul_assoc (-c)]
  refine mul_le_mul_of_nonneg_left (hM (a*x) l ?_ hl) (sqrt_nonneg _)
  rw [abs_mul,abs_of_pos hp,mul_comm 2 a]
  exact mul_le_mul_of_nonneg_left hx hp.le

#print axioms gaussianH_momentG_scaled
#print axioms entire_of_pairingG_decay
end Wigner.NegativeCorrection
