module
public import OpposingDefectDensity

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff Interval
open Real
namespace Defect

attribute [local instance] Measure.Subtype.measureSpace
variable {a b B ρ : ℝ} {K : ℝ → ℝ → ℂ} {E : Set ℝ}

theorem kernel_estimate (hab : a ≤ b) (hρ : 0 < ρ) (hB : 0 ≤ B) (hE : MeasurableSet E)
    (hc : Continuous (Function.uncurry K))
    (hk : ∀ U ∈ E, ∀ W ∈ Icc a b, ‖K U W‖ ≤ B * density ρ U) :
    Bound a b (E.indicator K) (B * √(π*(b-a))) := by
  obtain ⟨F,hF,he⟩ := vector_continuous a b hc
  have hs (U : ℝ) (hU : U ∈ E) : ‖F U‖^2 ≤ (B*density ρ U)^2 * (b-a) := by
    have h₁ : ‖⟪F U,F U⟫_ℂ‖ = ‖F U‖^2 := by rw [inner_self_eq_norm_sq_to_K]; simp
    rw [← h₁,gram_eq hab he,← abs_of_nonneg (sub_nonneg.mpr hab)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro W hW
    have hw : W ∈ [[a,b]] := Ioc_subset_Icc_self hW
    rw [uIcc_of_le hab] at hw
    rw [norm_mul,Complex.norm_conj,← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hk U hU W hw) 2
  intro u
  let G : ℝ → ℂ := E.indicator (fun U => ⟪F U,u⟫_ℂ)
  have hG : AEStronglyMeasurable G volume :=
    (hF.inner continuous_const).aestronglyMeasurable.indicator hE
  have hg : applyKernel (E.indicator K) u = G := by
    funext U
    by_cases hx : U ∈ E
    · rw [show G U = ⟪F U,u⟫_ℂ from indicator_of_mem hx _,← show applyKernel K u U =
          ⟪F U,u⟫_ℂ from congrFun (apply_eq he u) U]
      simp [applyKernel,hx]
    · simp [applyKernel,G,hx]
  let C := B^2*(b-a)*‖u‖^2
  have hC : 0 ≤ C := by unfold C; have := sub_nonneg.mpr hab; positivity
  have hb (U : ℝ) : ‖G U‖^2 ≤ C * (density ρ U)^2 := by
    by_cases hx : U ∈ E
    · have hl : ‖G U‖ ≤ ‖F U‖ * ‖u‖ := by
        rw [show G U = ⟪F U,u⟫_ℂ from indicator_of_mem hx _]
        exact norm_inner_le_norm _ _
      refine (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans ?_
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right (hs U hx) (sq_nonneg _)).trans_eq (by unfold C; ring)
    · rw [show G U = 0 from indicator_of_notMem hx _,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg hC (sq_nonneg _)
  obtain ⟨hi,hπ⟩ := density_sq hρ
  have hI := hi.const_mul C
  have hj : Integrable (fun U => ‖G U‖^2) :=
    hI.mono' (hG.norm.pow 2) (ae_of_all _ fun U => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hb U)
  rw [hg]
  refine ⟨(memLp_two_iff_integrable_sq_norm hG).mpr hj,?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [ltwo_sq,mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg pi_pos.le (sub_nonneg.mpr hab))]
  refine (integral_mono hj hI hb).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hπ hC).trans_eq (by unfold C; ring)

#print axioms kernel_estimate

end Defect
end Flandrin.OpposingTemporal.Stationary.Low
