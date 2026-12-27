module
public import ShearVacuumAverage
@[expose] public section
/-! A Gaussian average of Schwartz pairings has the same uniform bound.
No norm continuity of the undamped operator family is needed. -/
noncomputable section
namespace Flandrin.ShearVacuum
open Complex MeasureTheory FixedCount
variable {d : ℕ} {a C : ℝ}

def factor (a : ℝ) (p : Vec d) : ℂ := exp (-(a:ℂ)*∑ i, (p i:ℂ)^2)

theorem factor_norm (ha : 0 < a) (p : Vec d) : ‖factor a p‖ ≤ 1 := by
  rw [factor,norm_exp,ofReal_pow_sum_aux]
  rw [← ofReal_neg,← ofReal_mul,ofReal_re,Real.exp_le_one_iff,neg_mul]
  exact neg_nonpos.mpr (by positivity)
  where ofReal_pow_sum_aux : (∑ i, (p i:ℂ)^2) = ((∑ i, (p i)^2 : ℝ) : ℂ) := by push_cast; rfl

theorem contract_phase (ha : 0 < a) {v : PhaseX d → Vec d} (hv : Continuous v)
    {f : PhaseX d → ℂ} (hf : Integrable f (phaseVolume d))
    (hb : ∀ b, ‖∫ z, phaseCharacter b (v z)*f z ∂phaseVolume d‖ ≤ C) :
    ‖∫ z, factor a (v z)*f z ∂phaseVolume d‖ ≤ C := by
  let _ : SigmaFinite (phaseVolume d) := by unfold phaseVolume; infer_instance
  let w (x : Vec d) (z : PhaseX d) := (density a x : ℂ) * phaseCharacter x (v z) * f z
  have hi : Integrable (Function.uncurry w) (volume.prod (phaseVolume d)) := by
    apply ((density_L1 ha).mul_prod hf.norm).mono'
    · have hu : Continuous (fun p : Vec d × PhaseX d =>
         (density a p.1 : ℂ) * phaseCharacter p.1 (v p.2)) := by
        unfold phaseCharacter density weight1
        fun_prop
      exact hu.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd
    · filter_upwards with p
      simp [Function.uncurry,w,phaseCharacter_norm,abs_of_nonneg (density_pos ha _)]
  have he (z : PhaseX d) : factor a (v z)*f z = ∫ x, w x z := by
    unfold w
    rw [integral_mul_const,density_character ha]; rfl
  simp_rw [he]
  rw [← integral_integral_swap hi]
  calc
    _ ≤ (∫ b : Vec d, density a b * C) := by
      apply norm_integral_le_of_norm_le ((density_L1 ha).mul_const C)
      filter_upwards with b
      unfold w
      simp_rw [mul_assoc,integral_const_mul,norm_mul,norm_real,Real.norm_eq_abs,
        abs_of_nonneg (density_pos ha b)]
      exact mul_le_mul_of_nonneg_left (hb b) (density_pos ha _)
    _ = C := by rw [integral_mul_const,density_mass ha d,one_mul]

#print axioms contract_phase
end Flandrin.ShearVacuum
