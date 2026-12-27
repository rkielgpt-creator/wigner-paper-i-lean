module
public import OvalFlatJ

@[expose] public section

/-! Scaled Gaussian contour integrand and the real-axis tail. -/
noncomputable section
namespace Wigner.Oval
open Real Filter Set Topology MeasureTheory

def flatGaussianPair (F : ℂ → ℂ) (l d σ : ℝ) (v : ℂ) : ℂ :=
  Complex.exp (-(((v - (d:ℂ)*Complex.I)/(σ:ℂ))^2)) * flatJ l σ (F v)

variable {F : ℂ → ℂ} {l d σ T : ℝ}

theorem differentiable_flatGaussianPair (hF : Differentiable ℂ F) (hl : 0 < l)
    (d σ : ℝ) : Differentiable ℂ (flatGaussianPair F l d σ) := by
  exact Differentiable.mul (by fun_prop) ((differentiable_flatJ hl σ).comp hF)

theorem flatGaussianPair_norm (F : ℂ → ℂ) (l d σ : ℝ) (v : ℂ) :
    ‖flatGaussianPair F l d σ v‖ =
      exp (((v.im-d)^2 - v.re^2)/σ^2) * ‖flatJ l σ (F v)‖ := by
  rw [flatGaussianPair,norm_mul,Complex.norm_exp]
  congr 2
  simp [sq]
  ring

theorem flatGaussianPair_real_bound (hr : ∀ x : ℝ, (F x).im = 0)
    (hσ : 0 < σ) (l d v : ℝ) :
    ‖flatGaussianPair F l d σ v‖ ≤ exp ((d^2+l^2-v^2)/σ^2) * (√π/σ) := by
  rw [flatGaussianPair_norm,Complex.ofReal_im,Complex.ofReal_re,zero_sub,neg_sq]
  apply (mul_le_mul_of_nonneg_left (flatJ_real_bound hσ l (hr v)) (exp_pos _).le).trans_eq
  rw [← mul_assoc,← exp_add]
  ring_nf

theorem integrable_flatGaussianPair (hF : Differentiable ℂ F) (hr : ∀ x : ℝ, (F x).im = 0)
    (hl : 0 < l) (hσ : 0 < σ) (d : ℝ) :
    Integrable (fun v : ℝ => flatGaussianPair F l d σ v) := by
  have h := (differentiable_flatGaussianPair hF hl d σ).continuous.comp Complex.continuous_ofReal
  apply (((integrable_exp_neg_mul_sq (show 0 < 1/σ^2 by positivity)).const_mul
    (exp ((d^2+l^2)/σ^2))).mul_const (√π/σ)).mono' h.aestronglyMeasurable
  refine ae_of_all _ fun v => (flatGaussianPair_real_bound hr hσ l d v).trans_eq ?_
  rw [← exp_add]
  ring_nf

theorem flatGaussianPair_scale_exp {u : ℝ} (hs : 0 < σ) (hu : 1 ≤ u) :
    exp (-u / σ^2) ≤ σ^2 := by
  have h : 1/σ^2 ≤ u/σ^2 := div_le_div_of_nonneg_right hu (sq_nonneg _)
  have he : 1/σ^2 ≤ exp (u/σ^2) := by linarith only [h,add_one_le_exp (u/σ^2)]
  rw [neg_div,Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀ (exp_pos _)).mpr
    (by simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < σ^2)).mp he)

/-- The real tails of the scaled integral are uniformly of order at most σ. -/
theorem flatGaussianPair_tail_bound (hr : ∀ x : ℝ, (F x).im = 0)
    (hσ : 0 < σ) (hT : 2*(d^2+l^2+1) ≤ T^2) (hTp : 0 < T) :
    ‖(σ:ℂ)⁻¹ * ∫ v in (Ioc (-T) T)ᶜ, flatGaussianPair F l d σ v‖ ≤ √π * √(2*π) * σ := by
  let b := 1/(2*σ^2)
  let g := fun v : ℝ => exp (-b*v^2)
  have hg : Integrable g := integrable_exp_neg_mul_sq (by unfold b; positivity)
  have hb : ∀ᵐ v : ℝ ∂volume.restrict (Ioc (-T) T)ᶜ,
      ‖flatGaussianPair F l d σ v‖ ≤ (σ^2*(√π/σ))*g v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc.compl] with v hv
    have hv' : T^2 ≤ v^2 := by
      have hx : T ≤ |v| := by
        by_contra! h
        exact hv ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩
      simpa using pow_le_pow_left₀ hTp.le hx 2
    let u := v^2/2 - (d^2+l^2)
    have hu : 1 ≤ u := by unfold u; linarith
    have he : (d^2+l^2-v^2)/σ^2 = -u/σ^2 + (-b*v^2) := by unfold b u; ring
    apply (flatGaussianPair_real_bound hr hσ l d v).trans
    rw [he,Real.exp_add]
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (flatGaussianPair_scale_exp hσ hu)
        (exp_pos _).le) (by positivity : 0 ≤ √π/σ)).trans_eq
    unfold g
    ring
  have hi := hg.const_mul (σ^2*(√π/σ))
  have hn := norm_integral_le_of_norm_le (hi.integrableOn) hb
  have hw := hn.trans (setIntegral_le_integral hi (ae_of_all _ fun v => by unfold g; positivity))
  have he : π/b = (2*π)*σ^2 := by unfold b; rw [one_div,div_inv_eq_mul]; ring
  unfold g at hw
  rw [integral_const_mul,integral_gaussian,he,sqrt_mul (by positivity),sqrt_sq hσ.le] at hw
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hσ]
  apply (mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hσ.le)).trans_eq
  field_simp

theorem tendsto_flatGaussianPair_tail (hr : ∀ x : ℝ, (F x).im = 0)
    (hT : 2*(d^2+l^2+1) ≤ T^2) (hTp : 0 < T) :
    Tendsto (fun σ : ℝ => (σ:ℂ)⁻¹ * ∫ v in (Ioc (-T) T)ᶜ, flatGaussianPair F l d σ v)
      (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun σ : ℝ => √π * √(2*π) * σ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
      ((tendsto_id (α := ℝ) (x := 𝓝 (0:ℝ))).const_mul (√π * √(2*π))))
  apply squeeze_zero_norm' _ h
  filter_upwards [self_mem_nhdsWithin] with σ hσ using flatGaussianPair_tail_bound hr hσ hT hTp

#print axioms differentiable_flatGaussianPair
#print axioms integrable_flatGaussianPair
#print axioms flatGaussianPair_tail_bound
#print axioms tendsto_flatGaussianPair_tail
end Wigner.Oval
