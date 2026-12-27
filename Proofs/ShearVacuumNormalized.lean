module
public import ShearVacuumOddLimit
@[expose] public section
/-! Step weight in Mathlib frequencies. The small-scale odd profiles
are uniformly smooth even when the regularization scale changes. -/
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Complex Wigner.SupplementPV Set Filter
open scoped Real Topology
variable {a r v : ℝ}

def evenRegular (a r v x : ℝ) : ℂ :=
  (inverseBump (x/r)*inverseBump (v*x)*evenPart a x : ℝ)

theorem evenRegular_bound (ha : 0 < a) (r v : ℝ) :
    Integrable (evenRegular a r v) volume ∧ (∫ x, ‖evenRegular a r v x‖) ≤ π := by
  have hc : Continuous (inverseBump : ℝ → ℝ) := inverseBump.continuous
  have he : Continuous (evenPart a) :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun x => by dsimp; positivity)
  have h : Continuous (evenRegular a r v) := by unfold evenRegular; fun_prop
  have hb : ∀ᵐ x ∂volume, ‖evenRegular a r v x‖ ≤ ‖evenPart a x‖ := by
    filter_upwards with x
    rw [evenRegular,norm_real,Real.norm_eq_abs,abs_mul,abs_mul,
      abs_of_nonneg inverseBump.nonneg,abs_of_nonneg inverseBump.nonneg,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left
        inverseBump.nonneg inverseBump.le_one).trans inverseBump.le_one)
  obtain ⟨hi,hm⟩ := evenPart_mass ha
  have hj := hi.norm.mono' h.aestronglyMeasurable hb
  exact ⟨hj,(integral_mono_ae hj.norm hi.norm hb).trans_eq hm⟩

theorem denom_normalized (a x : ℝ) : stepDenominator a x =
    (2*(π:ℂ)) * (((a/(2*π):ℝ):ℂ) + I*x) := by
  unfold stepDenominator
  push_cast
  field_simp

theorem masked_step (ha : 0 < a) (r R L x : ℝ) :
    (inverseBump (x/r) : ℂ) * stepWeight a R L x =
    (2*(π:ℂ))⁻¹ * plusPhase x R *
      (evenRegular (a/(2*π)) r L⁻¹ x - I * oddRegular (a/(2*π)) r L⁻¹ x) := by
  have hc : inverseCutoff (L⁻¹*x) = (inverseBump (L⁻¹*x) : ℂ) := rfl
  rw [stepWeight,hc,denom_normalized,mul_inv,cauchy_parts (by positivity : 0 < a/(2*π))]
  unfold evenRegular oddRegular
  simp only [ofReal_mul]
  ring

def stepApprox (a r R L : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  (2*(π:ℂ))⁻¹ * plusPhase x R *
    (evenRegular (a/(2*π)) r L⁻¹ x - I * partialOdd (a/(2*π)) r L⁻¹ n x)

theorem stepApprox_L1 (ha : 0 < a) (hr : 0 < r) (R L : ℝ) :
    Tendsto (fun n => ∫ x, ‖stepApprox a r R L n x - inverseBump (x/r) * stepWeight a R L x‖)
      atTop (𝓝 0) := by
  have hh (x : ℝ) : ‖plusPhase x R‖ = 1 := by simp [plusPhase,norm_exp]
  have he (n : ℕ) (x : ℝ) : ‖stepApprox a r R L n x - inverseBump (x/r) * stepWeight a R L x‖ =
      ‖(2*(π:ℂ))⁻¹‖ * ‖partialOdd (a/(2*π)) r L⁻¹ n x - oddRegular (a/(2*π)) r L⁻¹ x‖ := by
    rw [stepApprox,masked_step ha,← mul_sub,sub_sub_sub_cancel_left,← mul_sub,
        norm_mul,norm_mul,norm_mul,hh,norm_I,mul_one,one_mul,norm_sub_rev]
  simp_rw [he,integral_const_mul]
  simpa only [mul_zero] using (partialOdd_L1 (by positivity : 0 < a/(2*π)) hr L⁻¹).2.const_mul
    ‖(2*(π:ℂ))⁻¹‖

#print axioms evenRegular_bound
#print axioms masked_step
#print axioms stepApprox_L1
end Flandrin.InverseCutoff
