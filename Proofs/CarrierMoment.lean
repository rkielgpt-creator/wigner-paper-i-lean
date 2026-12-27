module
public import CarrierMomentDef

@[expose] public section

/-!
First moment inversion for the height of a graph. We integrate in the
momentum center l, keeping the width and the cutoff separate until the
last estimate. The discarded part is bounded by a wider centered Gaussian.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Real Set MeasureTheory Filter

variable {σ M a y : ℝ}

theorem heightMoment_continuous (σ M : ℝ) : Continuous (heightMoment σ M) := by
  let f := fun y l : ℝ => l * exp (-(σ^2)*(l-y)^2)
  have hc : Continuous f.uncurry := by unfold f Function.uncurry; fun_prop
  have hh := continuous_parametric_integral_of_continuous (μ:=volume) hc
    (isCompact_Icc (a:=-(M/2)) (b:=M/2))
  unfold heightMoment
  simp_rw [←integral_Icc_eq_integral_Ioc]
  exact continuous_const.mul hh

private theorem centered_mass (hσ : 0 < σ) (y : ℝ) :
    (∫ l : ℝ, exp (-(σ^2)*(l-y)^2)) = √π/σ := by
  rw [integral_sub_right_eq_self (fun l : ℝ => exp (-(σ^2)*l^2)) y,
    integral_gaussian,sqrt_div pi_pos.le,sqrt_sq hσ.le]

private theorem moment_integrable (hσ : 0 < σ) (y : ℝ) :
    Integrable (fun l : ℝ => l * exp (-(σ^2)*(l-y)^2)) := by
  have h := pow_pos hσ 2
  have h1 := (integrable_mul_exp_neg_mul_sq h).comp_sub_right y
  have h2 := ((integrable_exp_neg_mul_sq h).comp_sub_right y).const_mul y
  apply (h1.add h2).congr
  filter_upwards with l
  change (l-y)*exp (-(σ^2)*(l-y)^2) + y*exp (-(σ^2)*(l-y)^2) = _
  ring

/-- The full normalized first moment equals the height without restrictions
on the size of the height relative to the modulation width. -/
theorem heightMoment_full (hσ : 0 < σ) (y : ℝ) :
    (σ / √π) * (∫ l : ℝ, l * exp (-(σ^2)*(l-y)^2)) = y := by
  have h := pow_pos hσ 2
  have he : (∫ t : ℝ, t * exp (-(σ^2)*t^2)) = 0 := by
    have hneg := integral_neg_eq_self (fun t : ℝ => t * exp (-(σ^2)*t^2))
      (μ:=(volume : Measure ℝ))
    simp only [neg_sq,neg_mul,integral_neg] at hneg
    simp only [neg_mul]
    linarith only [hneg]
  have h1 := (integrable_mul_exp_neg_mul_sq h).comp_sub_right y
  have h2 := ((integrable_exp_neg_mul_sq h).comp_sub_right y).const_mul y
  have heq (l : ℝ) : l * exp (-(σ^2)*(l-y)^2) =
      (l-y) * exp (-(σ^2)*(l-y)^2) + y*exp (-(σ^2)*(l-y)^2) := by ring
  simp_rw [heq]
  rw [integral_add h1 h2,
    integral_sub_right_eq_self (fun t : ℝ => t * exp (-(σ^2)*t^2)) y,
    he,zero_add,integral_const_mul,centered_mass hσ]
  have hp := sqrt_pos.mpr pi_pos
  field_simp

theorem heightMoment_bound (hσ : 0 < σ) (hM : 0 < M) (y : ℝ) :
    |heightMoment σ M y| ≤ M/2 := by
  let S := Ioc (-(M/2)) (M/2)
  have hi := ((integrable_exp_neg_mul_sq (pow_pos hσ 2)).comp_sub_right y).const_mul (M/2)
  have hh : ‖∫ l in S, l*exp (-(σ^2)*(l-y)^2)‖ ≤
      ∫ l : ℝ, M/2 * exp (-(σ^2)*(l-y)^2) := by
    refine le_trans ?_ (setIntegral_le_integral (s:=S) hi
      (ae_of_all _ fun t => mul_nonneg (half_pos hM).le (exp_pos _).le))
    refine norm_integral_le_of_norm_le hi.integrableOn ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet S from measurableSet_Ioc)] with l hl
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hl.1.le,hl.2⟩) (exp_pos _).le
  have hp := sqrt_pos.mpr pi_pos
  rw [Real.norm_eq_abs,integral_const_mul,centered_mass hσ] at hh
  rw [heightMoment,abs_mul,abs_of_pos (div_pos hσ hp)]
  refine (mul_le_mul_of_nonneg_left hh (div_pos hσ hp).le).trans_eq ?_
  field_simp

#print axioms heightMoment_continuous
#print axioms heightMoment_full
#print axioms heightMoment_bound


private theorem height_tail_point (hσ : 0 < σ) (hM : 0 < M) (hy : |y| ≤ M/8)
    {l : ℝ} (hl : l ∉ Ioc (-(M/2)) (M/2)) :
    ‖l * exp (-(σ^2)*(l-y)^2)‖ ≤
      (2/σ * exp (-(σ^2*M^2)/32)) * exp (-((σ/2)^2)*(l-y)^2) := by
  have hl' : M/2 ≤ |l| := by
    by_contra! h
    exact hl ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩
  have hd : |l| ≤ |l-y| + |y| := by
    simpa using abs_add_le (l-y) y
  have hlow : 3*M/8 ≤ |l-y| := by linarith only [hy,hl',hd]
  have hs : |l| ≤ 2 * |l-y| := by linarith only [hy,hM,hl',hd]
  have hq : M^2/8 ≤ (l-y)^2 := by
    have hh := pow_le_pow_left₀ (by positivity) hlow 2
    rw [sq_abs] at hh
    linarith only [hh,sq_nonneg M]
  have h1 : σ*|l-y| ≤ exp (σ^2*(l-y)^2/2) := by
    have hh := sq_nonneg (σ*|l-y| - 1)
    rw [sub_sq,mul_pow,sq_abs] at hh
    linarith only [hh,add_one_le_exp (σ^2*(l-y)^2/2)]
  have h2 : |l| ≤ 2/σ * exp (σ^2*(l-y)^2/2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hσ]
    linarith only [mul_le_mul_of_nonneg_left hs hσ.le,h1]
  rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (exp_pos _).le]
  apply (mul_le_mul_of_nonneg_right h2 (exp_pos _).le).trans
  rw [mul_assoc,mul_assoc,←exp_add,←exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg σ)]

/-- Uniform control of the part of the first moment lost by truncation. -/
theorem heightMoment_tail (hσ : 0 < σ) (hM : 0 < M) (hy : |y| ≤ M/8) :
    |heightMoment σ M y - y| ≤ 4/σ * exp (-(σ^2*M^2)/32) := by
  let S := Ioc (-(M/2)) (M/2)
  let f := fun l : ℝ => l*exp (-(σ^2)*(l-y)^2)
  let B := 2/σ * exp (-(σ^2*M^2)/32)
  have hσ' := half_pos hσ
  have hp := sqrt_pos.mpr pi_pos
  have hi := ((integrable_exp_neg_mul_sq (pow_pos hσ' 2)).comp_sub_right y).const_mul B
  have hb : 0 < B := by unfold B; positivity
  have htail : ‖∫ l in Sᶜ, f l‖ ≤ ∫ l : ℝ, B * exp (-((σ/2)^2)*(l-y)^2) := by
    refine le_trans ?_ (setIntegral_le_integral (s:=Sᶜ) hi
      (ae_of_all _ fun t => mul_nonneg hb.le (exp_pos _).le))
    refine norm_integral_le_of_norm_le hi.integrableOn ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet Sᶜ from measurableSet_Ioc.compl)]
      with l hl using height_tail_point hσ hM hy hl
  have hsplit : (∫ l in S, f l) + (∫ l in Sᶜ, f l) = ∫ l, f l :=
    integral_add_compl measurableSet_Ioc (moment_integrable hσ y)
  have hdiff : heightMoment σ M y - y = -((σ / √π) * (∫ l in Sᶜ, f l)) := by
    have hfull : (σ / √π) * (∫ l, f l) = y := heightMoment_full hσ y
    change (σ / √π) * (∫ l in S, f l) - y = _
    rw [← hsplit,mul_add] at hfull
    linarith only [hfull]
  rw [hdiff,abs_neg,abs_mul,abs_of_pos (div_pos hσ hp)]
  rw [Real.norm_eq_abs,integral_const_mul,centered_mass hσ'] at htail
  refine (mul_le_mul_of_nonneg_left htail (div_pos hσ hp).le).trans_eq ?_
  unfold B
  field_simp
  ring

theorem heightMoment_scaled (hσ : 0 < σ) (hM : 0 < M) (hs : σ^2 = a/M)
    (haM : 1 ≤ a*M) (hy : |y| ≤ M/8) :
    |heightMoment σ M y - y| ≤ 4*M*exp (-(a*M)/32) := by
  have hmul : σ^2*M^2 = a*M := by rw [hs]; field_simp
  have hs' : 1 ≤ σ*M := by
    have hh : 1 ≤ (σ*M)^2 := by rw [mul_pow,hmul]; exact haM
    nlinarith only [hh,mul_pos hσ hM]
  have hle : 4/σ ≤ 4*M := (div_le_iff₀ hσ).mpr (by linarith only [hs'])
  have htail := heightMoment_tail hσ hM hy
  rw [hmul] at htail
  exact htail.trans (mul_le_mul_of_nonneg_right hle (exp_pos _).le)

#print axioms heightMoment_tail
#print axioms heightMoment_scaled

end Wigner.NegativeCorrection
