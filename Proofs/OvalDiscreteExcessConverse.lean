module
public import OvalContactAnalyticChart
public import OvalContactRescaleGeometry

@[expose] public section

/-! The planar analytic-frontier converse at a progression of squared dilations. -/
noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology MeasureTheory Wigner.Fock
open scoped Pointwise

theorem analytic_frontier_of_discrete_excess {K : Set ℂ}
    (hK : IsCompact K) (hConv : Convex ℝ K) (hInt : (interior K).Nonempty)
    {a b c C : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hE : ∀ᶠ n : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
      (hK.smul (√(a*(n:ℝ)+b))) ≤ C*exp (-c*(n:ℝ))) :
    ∀ P ∈ frontier K, ∃ p : ℝ → ℂ,
      p π = P ∧
      (∀ᶠ u in 𝓝 π, AnalyticAt ℝ p u ∧ deriv p u ≠ 0 ∧ p u ∈ frontier K) ∧
      map p (𝓝 π) = 𝓝[frontier K] P ∧
      ∃ θ : ℂ → ℝ, AnalyticAt ℝ θ P ∧ θ P = π ∧
        (∀ᶠ u in 𝓝 π, θ (p u) = u) ∧
        (∀ᶠ z in 𝓝[frontier K] P, p (θ z) = z) := by
  intro P hP
  have hC : 0 ≤ max C 0 := le_max_right _ _
  have hbound : ∀ᶠ n : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
      (hK.smul (√(a*(n:ℝ)+b))) ≤ max C 0*exp (-c*(n:ℝ)) := by
    filter_upwards [hE] with n hn
    exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  have hm : 0 < √a := sqrt_pos.2 ha
  obtain ⟨hConv',hInt',hP'⟩ := rescaled_convex_frontier hConv hInt hm hP
  have hbound' := localizationExcess_rescale_progression hK ha hbound
  obtain ⟨q,hq,hreg,hchart,θ,hθ,ht,hl,hr⟩ :=
    exists_contact_analytic_chart (hK.smul (√a)) hConv' hInt' hc hC hbound' hP'
  obtain ⟨hp,hreg',hchart',hθ',ht',hl',hr'⟩ :=
    analytic_frontier_chart_unscale hm hq hreg hchart hθ ht hl hr
  exact ⟨_,hp,hreg',hchart',_,hθ',ht',hl',hr'⟩

#print axioms analytic_frontier_of_discrete_excess
end Wigner.Oval
