module
public import OvalRegularCriterion
public import OvalStrictFrontier

@[expose] public section

/-! Both exponential sufficiency conclusions with entirely real boundary hypotheses. -/
noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology MeasureTheory Wigner.Fock Wigner.Strip.Interior
open scoped Pointwise

variable {K : Set ℂ}

/-- The positive curvature direction of the exponential criterion for a compact
convex body, including the physical form and the full upper spectral bound. -/
theorem real_analytic_oval_dilates (hk : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (harc : RealAnalyticFrontier K) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ᶠ T : ℝ in atTop,
      (∀ f : WaveSpace, (∫ z in T • K, wignerLp 1 f f z).re ≤
        (1 + A * exp (-c*T^2)) * ‖f‖^2) ∧
      (∀ z ∈ spectrum ℂ (localization (h := 1) zero_lt_one (hk.smul T)),
        z.im = 0 ∧ z.re ≤ 1 + A * exp (-c*T^2)) ∧
      localizationExcess (h := 1) zero_lt_one (hk.smul T) ≤ A * exp (-c*T^2) := by
  exact regular_oval_dilates hk (harc.strictConvex hc hint) hint harc.complex_arcs

/-- The sequence implication holds for any positive affine progression. -/
theorem real_analytic_oval_dilates_progression (hk : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (harc : RealAnalyticFrontier K)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ B d : ℝ, 0 < B ∧ 0 < d ∧ ∀ᶠ n : ℕ in atTop, 0 < a*n+b ∧
      localizationExcess (h := 1) zero_lt_one (hk.smul (√(a*n+b))) ≤ B * exp (-d*n) := by
  obtain ⟨A,c,hA,hc',he⟩ := real_analytic_oval_dilates hk hc hint harc
  exact localizationExcess_progression hk hA hc' (he.mono fun _ h => h.2.2) ha b

#print axioms real_analytic_oval_dilates
#print axioms real_analytic_oval_dilates_progression
end Wigner.Oval
