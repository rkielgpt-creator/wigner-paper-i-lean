module
public import RadialDiscrete
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

@[expose] public section

noncomputable section
namespace WignerPaperOne
open MeasureTheory Set Real Filter
open scoped Pointwise ComplexConjugate

/-- Paper I, Theorem 6.2. Test all square-integrable waves at Planck
parameter one. Exponential decay of the upper excess on just one arithmetic
progression of squared dilation factors forces a regular analytic boundary.
The parametrization is one-to-one on its half-open fundamental period. -/
theorem analytic_boundary_from_discrete_mass {K : Set ℂ}
    (hK : IsCompact K) (hConv : Convex ℝ K) (hInt : (interior K).Nonempty)
    {a b c C : ℝ} (ha : 0 < a) (hc : 0 < c) (hC : 0 ≤ C)
    (h : ∀ᶠ n : ℕ in atTop, ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      (∫ z : ℂ in (√(a*(n:ℝ)+b)) • K,
        (2 * (π:ℂ))⁻¹ *
        ∫ y : ℝ, Complex.exp (-((z.im*y : ℝ) : ℂ) * Complex.I) *
          f (z.re + y/2) * conj (f (z.re - y/2))).re ≤
        (1 + C * exp (-c*(n:ℝ))) * ‖f‖^2) :
    ∃ γ : ℝ → ℂ, Function.Periodic γ (2*π) ∧ (∀ t, AnalyticAt ℝ γ t ∧ deriv γ t ≠ 0) ∧
      Set.range γ = frontier K ∧ Set.InjOn γ (Ico 0 (2*π)) := by
  apply Wigner.Oval.periodic_frontier_of_discrete_excess hK hConv hInt
    (b := b) (C := C) ha hc
  filter_upwards [h] with n hn
  apply (Wigner.Oval.localizationExcess_le_iff zero_lt_one
    (hK.smul (√(a*(n:ℝ)+b)))).mpr
  refine ⟨mul_nonneg hC (exp_pos _).le, ?_⟩
  simpa only [Wigner.Fock.wignerLp, Wigner.Fock.wigner, Wigner.Fock.oscillation,
    Complex.ofReal_one, mul_one, div_one] using hn

#print axioms analytic_boundary_from_discrete_mass
end WignerPaperOne
