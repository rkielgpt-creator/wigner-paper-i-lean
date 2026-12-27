module
public import OpposingLowSignedChart

@[expose] public section

/-! Both signs of frequency, both signs of the time coordinate and
arbitrary measurable signed detuning sets. The Jacobian uses absolute
values so the orientation is explicit throughout. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set
open scoped Pointwise
variable {b τ η q : ℝ} {S Z : Set ℝ}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem signed_detuning_negative (hb : 0 < b) (hτ : τ ≠ 0) (hη : η ≠ 0)
    (hm : MeasurableSet S) (F : ℝ → B) :
    (∫ t in {t : ℝ | t < 0 ∧ gamma b τ t/η ∈ S}, F t) =
      ∫ g in S, |4*b*τ/angularT b τ (η*g)*η| • F (-angularT b τ (η*g)) := by
  rw [← signed_detuning_integral hb hτ hη hm (fun t => F (-t))]
  have hγ : Measurable (fun t : ℝ => gamma b τ t/η) := by unfold gamma; fun_prop
  have h₁ : MeasurableSet {t : ℝ | t < 0 ∧ gamma b τ t/η ∈ S} :=
    measurableSet_Iio.inter (hγ hm)
  have h₂ : MeasurableSet {t : ℝ | 0 < t ∧ gamma b τ t/η ∈ S} :=
    measurableSet_Ioi.inter (hγ hm)
  rw [← integral_indicator h₁,← integral_indicator h₂,← integral_neg_eq_self _ volume]
  apply integral_congr_ae
  filter_upwards with t
  have hneg : -t ∈ {u : ℝ | u < 0 ∧ gamma b τ u/η ∈ S} ↔
      t ∈ {u : ℝ | 0 < u ∧ gamma b τ u/η ∈ S} := by
    change (-t < 0 ∧ gamma b τ (-t)/η ∈ S) ↔ (0 < t ∧ gamma b τ t/η ∈ S)
    rw [neg_lt_zero,gamma,gamma,neg_sq]
  by_cases h : t ∈ {u : ℝ | 0 < u ∧ gamma b τ u/η ∈ S}
  · rw [indicator_of_mem (hneg.mpr h),indicator_of_mem h]
  · rw [indicator_of_notMem (mt hneg.mp h),indicator_of_notMem h]


theorem signed_frequency_chart (hb : 0 < b) (hq : q ≠ 0) (hη : η ≠ 0)
    (hm : MeasurableSet S) (hz : MeasurableSet Z) (hZ : ∀ z ∈ Z, z ≠ 0)
    (negative : Bool) (F : ℝ → ℝ → B) :
    (∫ τ in (fun z => q*z) '' Z,
      ∫ t in {t : ℝ | (if negative then t < 0 else 0 < t) ∧ gamma b τ t/η ∈ S}, F τ t) =
      ∫ z in Z, ∫ g in S,
        (|q| * |4*b*(q*z)/angularT b (q*z) (η*g)*η|) •
          F (q*z) (if negative then -angularT b (q*z) (η*g) else angularT b (q*z) (η*g)) := by
  have hi : InjOn (fun z => q*z) Z := fun _ _ _ _ he => mul_left_cancel₀ hq he
  have hd (z : ℝ) (_ : z ∈ Z) : HasDerivWithinAt (fun u => q*u) q Z z := by
    simpa using ((hasDerivAt_id' z).const_mul q).hasDerivWithinAt (s:=Z)
  rw [integral_image_eq_integral_abs_deriv_smul hz hd hi]
  apply setIntegral_congr_fun hz
  intro z hz'
  have ht := mul_ne_zero hq (hZ z hz')
  cases negative
  · simp only [Bool.false_eq_true,ite_false]
    rw [signed_detuning_integral hb ht hη hm,← integral_smul]
    simp only [smul_smul]
  · simp only [ite_true]
    rw [signed_detuning_negative hb ht hη hm,← integral_smul]
    simp only [smul_smul]

end Wigner.Opposing.Tube
