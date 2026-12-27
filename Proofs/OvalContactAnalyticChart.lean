module
public import OvalContactAnalyticRadius
public import OvalAffinePolarChart

@[expose] public section

/-! A regular analytic chart with a two-sided local inverse at every
frontier point, from the excess estimate on the progression n+b. -/
noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology Wigner.Fock
open scoped Pointwise

/-- The entire local physical frontier is the image of the regular
real analytic chart. The parameter inverse is analytic on an ambient
neighborhood of the prescribed point. -/
theorem exists_contact_analytic_chart {K : Set ℂ}
    (hK : IsCompact K) (hConv : Convex ℝ K)
    (hInt : (interior K).Nonempty) {b c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hE : ∀ᶠ n : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
      (hK.smul (√((n:ℝ)+b))) ≤ C*exp (-c*(n:ℝ)))
    {P : ℂ} (hP : P ∈ frontier K) :
    ∃ p : ℝ → ℂ, p π = P ∧
      (∀ᶠ u in 𝓝 π, AnalyticAt ℝ p u ∧ deriv p u ≠ 0 ∧ p u ∈ frontier K) ∧
      map p (𝓝 π) = 𝓝[frontier K] P ∧
      ∃ θ : ℂ → ℝ, AnalyticAt ℝ θ P ∧ θ P = π ∧
        (∀ᶠ u in 𝓝 π, θ (p u) = u) ∧ (∀ᶠ z in 𝓝[frontier K] P, p (θ z) = z) := by
  obtain ⟨w,t,s,d,r,hs,hd,hAt,hr,hrπ,han⟩ :=
    exists_contact_analytic_radius hK hConv hInt hc hC hE hP
  exact ⟨fun u => affinePhase w t s (circleMap 0 (r u) u),
    angular_affine_polar_chart hs hd hAt hr hrπ han⟩

#print axioms exists_contact_analytic_chart
end Wigner.Oval
end
