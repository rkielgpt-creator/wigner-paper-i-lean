module
public import CarrierMomentDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! Lemma 3.4. Recover the truncated first moment from the modulation
primitive, including both endpoint terms from integration by parts. -/
noncomputable section
namespace Wigner.NegativeCorrection
open MeasureTheory Real Set

def momentG (σ y l : ℝ) : ℝ :=
  σ * ∫ p in Iic y, exp (-(σ^2)*(p-l)^2)

variable {σ M : ℝ}

theorem momentG_shift (σ y l : ℝ) :
    momentG σ y l = σ * ∫ p in Iic (y-l), exp (-(σ^2)*p^2) := by
  let w := fun p : ℝ => exp (-(σ^2)*p^2)
  unfold momentG
  congr 1
  rw [← integral_indicator measurableSet_Iic,← integral_indicator measurableSet_Iic,
    ← integral_sub_right_eq_self ((Iic (y-l)).indicator w) l]
  apply integral_congr_ae
  filter_upwards with p
  simp [Set.indicator,w]

private def momentCDF (σ x : ℝ) := ∫ p in Iic x, exp (-(σ^2)*p^2)

private lemma momentCDF_deriv (hσ : 0 < σ) (x : ℝ) :
    HasDerivAt (momentCDF σ) (exp (-(σ^2)*x^2)) x := by
  let w := fun p : ℝ => exp (-(σ^2)*p^2)
  have hi : Integrable w := integrable_exp_neg_mul_sq (sq_pos_of_pos hσ)
  have hc : Continuous w := by unfold w; fun_prop
  have he : momentCDF σ = fun t => (∫ p in (0:ℝ)..t, w p) + ∫ p in Iic 0, w p := by
    funext t
    exact (sub_eq_iff_eq_add.mp (intervalIntegral.integral_Iic_sub_Iic
      (hi.integrableOn (s:=Iic 0)) (hi.integrableOn (s:=Iic t))))
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add_const _

theorem momentG_continuous (hσ : 0 < σ) :
    Continuous (fun p : ℝ × ℝ => momentG σ p.1 p.2) := by
  have hc : Continuous (momentCDF σ) := continuous_iff_continuousAt.mpr fun x =>
    (momentCDF_deriv hσ x).continuousAt
  simp_rw [momentG_shift]
  exact continuous_const.mul (hc.comp (continuous_fst.sub continuous_snd))

theorem momentG_deriv (hσ : 0 < σ) (y l : ℝ) :
    HasDerivAt (momentG σ y) (-σ * exp (-(σ^2)*(l-y)^2)) l := by
  have he : momentG σ y = fun t => σ * momentCDF σ (y-t) :=
    funext (momentG_shift σ y)
  rw [he,← neg_sq (l-y),neg_sub]
  convert ((momentCDF_deriv hσ (y-l)).comp l ((hasDerivAt_id' l).const_sub y)).const_mul σ using 1
  · rfl
  · ring

theorem momentG_bound (hσ : 0 < σ) (y l : ℝ) : |momentG σ y l| ≤ √π := by
  let w := fun p : ℝ => exp (-(σ^2)*p^2)
  have hi : Integrable w := integrable_exp_neg_mul_sq (sq_pos_of_pos hσ)
  have hp : ∀ᵐ p, 0 ≤ w p := ae_of_all _ fun p => (exp_pos _).le
  rw [momentG_shift,abs_mul,abs_of_pos hσ,
    abs_of_nonneg (setIntegral_nonneg measurableSet_Iic fun _ _ => (exp_pos _).le)]
  refine (mul_le_mul_of_nonneg_left (setIntegral_le_integral hi hp) hσ.le).trans_eq ?_
  unfold w
  rw [integral_gaussian,sqrt_div pi_pos.le,sqrt_sq hσ.le,mul_div_cancel₀ _ hσ.ne']

theorem heightMoment_parts (hσ : 0 < σ) (hM : 0 ≤ M) (y : ℝ) :
    √π * heightMoment σ M y =
      (∫ l in Ioc (-(M/2)) (M/2), momentG σ y l) -
        (M/2) * momentG σ y (M/2) - (M/2) * momentG σ y (-(M/2)) := by
  let w := fun l : ℝ => l * exp (-(σ^2)*(l-y)^2)
  have hg : Continuous (momentG σ y) :=
    continuous_iff_continuousAt.mpr fun l => (momentG_deriv hσ y l).continuousAt
  have hw : Continuous w := by unfold w; fun_prop
  have hd (l : ℝ) : HasDerivAt (fun t => t * momentG σ y t)
      (momentG σ y l - σ * w l) l := by
    convert (hasDerivAt_id' l).mul (momentG_deriv hσ y l) using 1
    unfold w
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=-(M/2)) (b:=M/2)
    (f := fun t => t * momentG σ y t) (f' := fun l => momentG σ y l - σ * w l)
    (fun l _ => hd l) ((hg.sub (continuous_const.mul hw)).intervalIntegrable _ _)
  have hm : Continuous (fun l => σ * w l) := continuous_const.mul hw
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _)
    (hm.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (by linarith : -(M/2) ≤ M/2),
    intervalIntegral.integral_of_le (by linarith : -(M/2) ≤ M/2)] at h
  unfold heightMoment
  rw [← mul_assoc,mul_div_cancel₀ _ (sqrt_pos.mpr pi_pos).ne']
  unfold w at h
  linarith only [h]

#print axioms momentG_shift
#print axioms momentG_deriv
#print axioms momentG_bound
#print axioms heightMoment_parts
end Wigner.NegativeCorrection
