module
public import OpposingEnergyBand
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Algebra.Order.Field.Pointwise
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube

open MeasureTheory Set
open scoped Pointwise

/-- The inverse time chart on a retained positive-frequency band. -/
theorem retained_time_inverse {b τ η G : ℝ} (hb : 1 ≤ b) (hτ : 0 < τ) (hη : 0 < η)
    (hs : η*G ≤ τ/4) {g : ℝ} (hg : g ∈ Icc (-G) G) :
    0 < angularT b τ (η*g) ∧ gamma b τ (angularT b τ (η*g))/η = g := by
  have hsmall : |η*g| ≤ τ/4 := by
    rw [abs_mul,abs_of_pos hη]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr hg) hη.le).trans hs
  have hrad := (separatedT_lower_dot hb hτ le_rfl hsmall).2.2
  constructor
  · unfold angularT; positivity
  · rw [separated_gamma_angularT_dot (zero_lt_one.trans_le hb).ne' hτ.ne' hrad.le]
    exact mul_div_cancel_left₀ _ hη.ne'

theorem retained_time_image {b τ η G : ℝ} (hb : 1 ≤ b) (hτ : 0 < τ) (hη : 0 < η)
    (hs : η*G ≤ τ/4) (s : Set ℝ) (hsub : s ⊆ Icc (-G) G) :
    (fun g => angularT b τ (η*g)) '' s = {t : ℝ | 0 < t ∧ gamma b τ t/η ∈ s} := by
  ext t
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨ht,hγ⟩ := retained_time_inverse hb hτ hη hs (hsub hg)
    exact ⟨ht,by rw [hγ]; exact hg⟩
  · rintro ⟨ht,hg⟩
    refine ⟨_,hg,?_⟩
    dsimp only
    rw [mul_div_cancel₀ _ hη.ne']
    exact (gamma_center (zero_lt_one.trans_le hb) hτ ht.le).symm

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The time substitution applies to any measurable selection of the
signed detuning coordinate, including both annuli simultaneously. -/
theorem retained_time_integral {b τ η G : ℝ} (hb : 1 ≤ b) (hτ : 0 < τ) (hη : 0 < η)
    (hs : η*G ≤ τ/4) {s : Set ℝ} (hm : MeasurableSet s) (hsub : s ⊆ Icc (-G) G)
    (F : ℝ → B) :
    (∫ t in {t : ℝ | 0 < t ∧ gamma b τ t/η ∈ s}, F t) =
      ∫ g in s, (4*b*τ/angularT b τ (η*g)*η) • F (angularT b τ (η*g)) := by
  let T (g : ℝ) := angularT b τ (η*g)
  let J (g : ℝ) := 4*b*τ/T g*η
  have hT : InjOn T s := by
    intro x hx y hy hxy
    have h₁ := (retained_time_inverse hb hτ hη hs (hsub hx)).2
    have h₂ := (retained_time_inverse hb hτ hη hs (hsub hy)).2
    exact h₁.symm.trans ((congrArg (fun t => gamma b τ t/η) hxy).trans h₂)
  have hD (g : ℝ) (hg : g ∈ s) : HasDerivWithinAt T (J g) s g := by
    have hsmall : |η*g| ≤ τ/4 := by
      rw [abs_mul,abs_of_pos hη]
      exact (mul_le_mul_of_nonneg_left (abs_le.mpr (hsub hg)) hη.le).trans hs
    have hrad := (separatedT_lower_dot hb hτ le_rfl hsmall).2.2
    have h := (angularT_derivative hrad |>.comp g ((hasDerivAt_id' g).const_mul η))
    rw [mul_one] at h
    exact h.hasDerivWithinAt
  rw [← retained_time_image hb hτ hη hs s hsub,integral_image_eq_integral_abs_deriv_smul hm hD hT]
  apply setIntegral_congr_fun hm
  intro g hg
  have ht : 0 < T g := (retained_time_inverse hb hτ hη hs (hsub hg)).1
  have hb0 := zero_lt_one.trans_le hb
  change |J g| • F (T g) = J g • F (T g)
  rw [abs_of_pos (show 0 < J g by unfold J; positivity)]

/-- Original positive τ,t integral with a signed detuning mask. Its
Jacobian is q times the positive derivative of t in g. -/
theorem retained_positive_chart [CompleteSpace B] {b q η G l u : ℝ} (hb : 1 ≤ b) (hq : 0 < q)
    (hη : 0 < η) (hl : 0 < l) (hs : η*G ≤ q*l/4) (F : ℝ → ℝ → B)
    (hOff : ∀ τ ∈ Icc (q*l) (q*u), ∀ t : ℝ, 0 < t → G < |gamma b τ t/η| → F τ t = 0) :
    (∫ τ in Icc (q*l) (q*u), ∫ t in Ioi (0:ℝ), F τ t) =
      ∫ z in Icc l u, ∫ g in Ioc (-G) G,
        (q*(4*b*(q*z)/angularT b (q*z) (η*g)*η)) •
          F (q*z) (angularT b (q*z) (η*g)) := by
  let H (τ : ℝ) := ∫ t in Ioi (0:ℝ), F τ t
  have hscale := Measure.setIntegral_comp_smul_of_pos (volume:Measure ℝ) H (Icc l u) hq
  rw [Module.finrank_self,pow_one,LinearOrderedField.smul_Icc hq] at hscale
  change (∫ z in Icc l u, H (q*z)) = q⁻¹ • ∫ τ in Icc (q*l) (q*u), H τ at hscale
  have hQ : (∫ τ in Icc (q*l) (q*u), H τ) = q • ∫ z in Icc l u, H (q*z) := by
    rw [hscale,smul_smul,mul_inv_cancel₀ hq.ne',one_smul]
  change (∫ τ in Icc (q*l) (q*u), H τ) = _
  rw [hQ,← integral_smul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro z hz
  dsimp only
  have hτ := mul_pos hq (hl.trans_le hz.1)
  have hmem : q*z ∈ Icc (q*l) (q*u) :=
    ⟨mul_le_mul_of_nonneg_left hz.1 hq.le,mul_le_mul_of_nonneg_left hz.2 hq.le⟩
  have hsmall := hs.trans (div_le_div_of_nonneg_right hmem.1 (by norm_num : (0:ℝ) ≤ 4))
  let S := {t : ℝ | 0 < t ∧ gamma b (q*z) t/η ∈ Icc (-G) G}
  have hcut : (∫ t in S, F (q*z) t) = H (q*z) := by
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show S ⊆ Ioi 0 from fun _ h => h.1)
    intro t ht
    exact hOff _ hmem t ht.1 (lt_of_not_ge (fun h => ht.2 ⟨ht.1,abs_le.mp h⟩))
  rw [← hcut]
  unfold S
  rw [retained_time_integral hb hτ hη hsmall measurableSet_Icc (Subset.refl _),
    integral_Icc_eq_integral_Ioc,← integral_smul]
  simp only [smul_smul]

#print axioms retained_time_inverse
#print axioms retained_time_image
#print axioms retained_time_integral
#print axioms retained_positive_chart
end Wigner.Opposing.Tube
