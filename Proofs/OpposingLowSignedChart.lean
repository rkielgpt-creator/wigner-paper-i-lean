module
public import OpposingRetainedChart

@[expose] public section

/-! Signed detuning with no comparison between the two scales.
The inverse chart is used only where its radicand is positive.
On the complementary set the displayed density vanishes. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set
open scoped Pointwise
variable {b τ η : ℝ} {S : Set ℝ}

def detuningRad (b τ η g : ℝ) := 1+b*τ^2+2*b*τ*(η*g)

theorem signed_detuning_inverse (hb : 0 < b) (hτ : τ ≠ 0) (hη : η ≠ 0)
    {g : ℝ} (hg : 0 < detuningRad b τ η g) :
    0 < angularT b τ (η*g) ∧ gamma b τ (angularT b τ (η*g))/η = g := by
  refine ⟨mul_pos (by norm_num) (Real.sqrt_pos.mpr hg),?_⟩
  rw [separated_gamma_angularT_dot hb.ne' hτ hg.le,mul_div_cancel_left₀ _ hη]

theorem signed_detuning_image (hb : 0 < b) (hτ : τ ≠ 0) (hη : η ≠ 0) (S : Set ℝ) :
    (fun g => angularT b τ (η*g)) '' (S ∩ {g | 0 < detuningRad b τ η g}) =
      {t : ℝ | 0 < t ∧ gamma b τ t/η ∈ S} := by
  ext t
  constructor
  · rintro ⟨g,⟨hg,hr⟩,rfl⟩
    obtain ⟨ht,he⟩ := signed_detuning_inverse hb hτ hη hr
    exact ⟨ht,by rw [he]; exact hg⟩
  · rintro ⟨ht,hg⟩
    have he : detuningRad b τ η (gamma b τ t/η) = t^2/4 := by
      rw [detuningRad,mul_div_cancel₀ _ hη,← gamma_identity hb.ne' hτ]
    refine ⟨gamma b τ t/η,⟨hg,show 0 < detuningRad _ _ _ _ by rw [he]; positivity⟩,?_⟩
    change 2 * Real.sqrt (detuningRad b τ η (gamma b τ t/η)) = t
    rw [he,show t^2/4 = (t/2)^2 by ring,Real.sqrt_sq (by positivity)]
    ring

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem signed_detuning_integral (hb : 0 < b) (hτ : τ ≠ 0) (hη : η ≠ 0)
    (hm : MeasurableSet S) (F : ℝ → B) :
    (∫ t in {t : ℝ | 0 < t ∧ gamma b τ t/η ∈ S}, F t) =
      ∫ g in S, |4*b*τ/angularT b τ (η*g)*η| • F (angularT b τ (η*g)) := by
  let T (g : ℝ) := angularT b τ (η*g)
  let J (g : ℝ) := 4*b*τ/T g*η
  let A := S ∩ {g | 0 < detuningRad b τ η g}
  have ha : MeasurableSet A := hm.inter
    (measurableSet_lt measurable_const (by unfold detuningRad; fun_prop))
  have hi : InjOn T A := by
    intro x hx y hy hxy
    have h₁ := (signed_detuning_inverse hb hτ hη hx.2).2
    have h₂ := (signed_detuning_inverse hb hτ hη hy.2).2
    exact h₁.symm.trans ((congrArg (fun t => gamma b τ t/η) hxy).trans h₂)
  have hd (g : ℝ) (hg : g ∈ A) : HasDerivWithinAt T (J g) A g := by
    have hr : 0 < 1+b*τ^2+2*b*τ*(η*g) := hg.2
    have h := (angularT_derivative hr |>.comp g ((hasDerivAt_id' g).const_mul η))
    rw [mul_one] at h
    exact h.hasDerivWithinAt
  rw [← signed_detuning_image hb hτ hη S,integral_image_eq_integral_abs_deriv_smul ha hd hi]
  symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm (show A ⊆ S from inter_subset_left)
  intro g hg
  have hr : detuningRad b τ η g ≤ 0 := le_of_not_gt (fun h => hg.2 ⟨hg.1,h⟩)
  have hz : angularT b τ (η*g) = 0 := by
    change 2*Real.sqrt (detuningRad b τ η g) = 0
    rw [Real.sqrt_eq_zero_of_nonpos hr,mul_zero]
  simp only [hz,div_zero,zero_mul,abs_zero,zero_smul]

end Wigner.Opposing.Tube
