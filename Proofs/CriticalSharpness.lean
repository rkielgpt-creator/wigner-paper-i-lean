module
public import CriticalSpectral
public import RateCriticalProfile

@[expose] public section

/-! Theorem 5.6, failure at or above the critical-width endpoint.
The witness class has an entire profile, positive curvature and half-period π. -/
noncomputable section
namespace Wigner.Oval.StripProfile
open Real Wigner.Fock Wigner.Strip.Endpoint

theorem critical_examples : StrictRateExamples Rate.crit_pos :=
  critical_strictRateExamples critical_shift_spectral

/-- The endpoint obstruction holds in every strip neighborhood, with
an arbitrary lower cutoff on the observation radius. -/
theorem critical_large_ratio {ε : ℝ} (hε : 0 < ε) (M C : ℝ) :
    ∃ (P : StripProfile critical True True) (R : ℝ),
      Differentiable ℂ P.F ∧ dist P diskProfile < ε ∧ M < R ∧
      C * exp (-(R^2)) < P.excess Rate.crit_pos R := by
  simpa only [Rate.gamma_critical,neg_one_mul] using
    endpoint_large_ratio Rate.crit_pos le_rfl critical_examples hε M C

theorem critical_no_uniform_rate {g : ℝ} (hg : 1 ≤ g) :
    ¬ ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ P : StripProfile critical True True,
      Differentiable ℂ P.F → dist P diskProfile < ε → ∀ R : ℝ, 1 ≤ R →
      P.excess Rate.crit_pos R ≤ C * exp (-g * R^2) :=
  no_uniform_rate_at_or_above Rate.crit_pos le_rfl critical_examples
    (by rwa [Rate.gamma_critical])

#print axioms critical_examples
#print axioms critical_large_ratio
#print axioms critical_no_uniform_rate
end Wigner.Oval.StripProfile
