module
public import ShearVacuumLeg
@[expose] public section
/-! Uniform scalar costs for all nonsingular legs in dimension at least two. -/
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Complex Filter FixedCount OpposingGlobal Shear
open scoped Real
variable {d : ℕ} {w : ℝ}

def decay (d : ℕ) (x : ℝ) := (2/(1+|2*π*x|))^d

theorem decay_L1 (hd : 2 ≤ d) : Integrable (decay d) volume := by
  have hi : Integrable (fun x : ℝ => (1+‖x‖)^(-(d:ℝ))) :=
    integrable_one_add_norm (by norm_num; exact_mod_cast (by omega : 1 < d))
  have he (x : ℝ) : decay d x = (2:ℝ)^d * (1+‖(2*π) • x‖)^(-(d:ℝ)) := by
    rw [decay,smul_eq_mul,Real.norm_eq_abs,div_pow,Real.rpow_neg (by positivity),
      Real.rpow_natCast,div_eq_mul_inv]
  simp_rw [funext he]
  exact (hi.comp_smul (by positivity : 2*π ≠ 0)).const_mul _

theorem decay_uniform (d : ℕ) (x : ℝ) : decay d x ≤ 2^d := by
  apply pow_le_pow_left₀ (by positivity)
  exact div_le_self (by norm_num) (le_add_of_nonneg_right (abs_nonneg _))

theorem outside_bound (hw : 0 < w) (R : ℝ) (n j : ℕ) (x : ℝ) :
    ‖outside w R n j x‖ ≤ (w/2)⁻¹ := by
  by_cases hx : |2*π*x| ≤ w/2
  · have h₀ : |x/(w/(4*π))| ≤ 1 := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π)] at hx
      rw [abs_div,abs_of_pos (by positivity : 0 < w/(4*π)),div_le_one (by positivity)]
      field_simp
      linarith
    simpa [outside,outerStep,bump_one h₀] using (show 0 ≤ (w/2)⁻¹ by positivity)
  let a := R⁻¹/2
  have he : ‖stepWeight a R (cutoffScale n) x‖ ≤ (w/2)⁻¹ := by
    have h := abs_im_le_norm (dampFreq a (2*π*x))
    rw [dampFreq_im] at h
    rw [stepWeight,mul_right_comm,← uncutStepWeight,norm_mul,uncutStepWeight_norm]
    exact (mul_le_of_le_one_right (by positivity) (inverseCutoff_norm_le _)).trans
      (inv_anti₀ (by positivity : 0 < w/2) ((le_of_not_ge hx).trans h))
  have hk : ‖(1:ℂ) - inverseBump (x/(w/(4*π)))‖ ≤ 1 := by
    rw [← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr inverseBump.le_one)]
    exact sub_le_self _ inverseBump.nonneg
  unfold outside outerStep
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hk).trans he

structure LegCost (d : ℕ) (X : Leg) (B : ℝ) : Prop where
  regular : regularLeg X
  nonneg : 0 ≤ B
  bound : ∀ R, 1 ≤ R → ∀ n j, (∫ x, ‖X R n j x‖ * decay d x) ≤ B

theorem LegCost.exists_even (d : ℕ) (w : ℝ) : LegCost d (evenLeg w) (2^d) := by
  refine ⟨evenLeg_regular w,by positivity,fun R hR n j => ?_⟩
  have hi := (evenLeg_regular w R hR n j).norm.mul_const ((2:ℝ)^d)
  refine (integral_mono_of_nonneg ?_ hi ?_).trans ?_
  · filter_upwards with x
    unfold decay
    positivity
  · exact ae_of_all _ fun x => mul_le_mul_of_nonneg_left (decay_uniform d x) (norm_nonneg _)
  · rw [integral_mul_const]
    exact mul_le_of_le_one_left (by positivity) (evenLeg_mass hR w n j)

theorem LegCost.exists_outside (hd : 2 ≤ d) (hw : 0 < w) : ∃ B, LegCost d (outside w) B := by
  have hi := (decay_L1 hd).const_mul (w/2)⁻¹
  refine ⟨∫ x, (w/2)⁻¹ * decay d x, outside_regular w,
    integral_nonneg (fun _ => by unfold decay; positivity), fun R _ n j => ?_⟩
  refine integral_mono_of_nonneg ?_ hi ?_
  · filter_upwards with x
    unfold decay
    positivity
  · exact ae_of_all _ fun x => mul_le_mul_of_nonneg_right (outside_bound hw R n j x)
      (by unfold decay; positivity)

#print axioms LegCost.exists_outside
#print axioms LegCost.exists_even
end Flandrin.InverseCutoff
