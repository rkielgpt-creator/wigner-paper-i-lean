module
public import OpposingLowSignedFrequency

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set
open scoped Pointwise

/-- The positive quadrant identity for any two positive scales.
The off-band condition concerns the support of the integrand only. -/
theorem wide_positive_chart {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {b q η G l u : ℝ} (hb : 0 < b) (hq : 0 < q) (hη : 0 < η) (hl : 0 < l)
    (F : ℝ → ℝ → B)
    (hOff : ∀ τ ∈ Icc (q*l) (q*u), ∀ t : ℝ, 0 < t → G < |gamma b τ t/η| → F τ t = 0) :
    (∫ τ in Icc (q*l) (q*u), ∫ t in Ioi (0:ℝ), F τ t) =
      ∫ z in Icc l u, ∫ g in Ioc (-G) G,
        (q*(4*b*(q*z)/angularT b (q*z) (η*g)*η)) •
          F (q*z) (angularT b (q*z) (η*g)) := by
  have he := signed_frequency_chart hb hq.ne' hη.ne' (S:=Icc (-G) G) measurableSet_Icc
    (Z:=Icc l u) measurableSet_Icc (fun z hz => (hl.trans_le hz.1).ne') false F
  have hI : (fun z => q*z) '' Icc l u = Icc (q*l) (q*u) := LinearOrderedField.smul_Icc hq
  simp only [hI,Bool.false_eq_true,ite_false,abs_of_pos hq] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply setIntegral_congr_fun measurableSet_Icc
    intro τ hτ
    dsimp only
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show {t : ℝ | 0 < t ∧ gamma b τ t/η ∈ Icc (-G) G} ⊆ Ioi 0 from fun _ h => h.1)
    intro t ht
    exact hOff τ hτ t ht.1 (lt_of_not_ge fun h => ht.2 ⟨ht.1,abs_le.mp h⟩)
  · apply setIntegral_congr_fun measurableSet_Icc
    intro z hz
    dsimp only
    rw [integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro g _
    dsimp only
    have hz' := hl.trans_le hz.1
    have hj : 0 ≤ 4*b*(q*z)/angularT b (q*z) (η*g)*η := by unfold angularT; positivity
    rw [abs_of_nonneg hj]

end Wigner.Opposing.Tube
