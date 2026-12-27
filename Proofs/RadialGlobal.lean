module
public import OvalAngularPolar
public import OvalDiscreteExcessConverse

@[expose] public section

/-! Gluing the boundary charts using uniqueness of positive ray endpoints. -/
noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology MeasureTheory Wigner.Fock
open scoped Pointwise

variable {K : Set ℂ} {c : ℂ} {r : ℝ → ℝ}
    (hr : ∀ t, 0 < r t ∧ c + (r t:ℂ) * Complex.exp ((t:ℂ) * Complex.I) ∈ frontier K)
    (huq : ∀ t s : ℝ, 0 < s → c + (s:ℂ) * Complex.exp ((t:ℂ) * Complex.I) ∈ frontier K →
      s = r t)
include hr huq

/-- Once a local inverse of the angular coordinate is known, the signed
coordinate on the ray is positive near the base point. It agrees there
with the uniquely specified radius. -/
theorem analytic_radius_from_chart {θ a : ℝ} {p : ℝ → ℂ} {u : ℝ → ℝ}
    (hp : AnalyticAt ℝ p a) (he : p a = c + (r θ:ℂ) * Complex.exp ((θ:ℂ) * Complex.I))
    (hf : ∀ᶠ x in 𝓝 a, p x ∈ frontier K) (hu : AnalyticAt ℝ u θ) (hua : u θ = a)
    (hline : ∀ᶠ t in 𝓝 θ, ((p (u t) - c) / Complex.exp ((t:ℂ) * Complex.I)).im = 0) :
    AnalyticAt ℝ r θ := by
  let w : ℝ → ℂ := fun t => (p (u t) - c) / Complex.exp ((t:ℂ) * Complex.I)
  have hp' : AnalyticAt ℝ p (u θ) := by rwa [hua]
  have hE : AnalyticAt ℝ Complex.exp ((θ:ℂ) * Complex.I) :=
    analyticAt_cexp.restrictScalars
  have hI : AnalyticAt ℝ (fun t : ℝ => (t:ℂ) * Complex.I) θ :=
    (Complex.ofRealCLM.analyticAt θ).fun_mul analyticAt_const
  have hw : AnalyticAt ℝ w θ :=
    ((hp'.fun_comp hu).fun_sub (analyticAt_const (v := c))).fun_div
      (hE.fun_comp (f := fun t : ℝ => (t:ℂ) * Complex.I) hI) (Complex.exp_ne_zero _)
  have hre : AnalyticAt ℝ (fun t => (w t).re) θ :=
    (Complex.reCLM.analyticAt _).fun_comp hw
  have h0 : w θ = (r θ : ℂ) := by
    dsimp [w]
    rw [hua, he, add_sub_cancel_left, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  have hpos : 0 < (w θ).re := by rw [h0, Complex.ofReal_re]; exact (hr θ).1
  have hmem : ∀ᶠ x in 𝓝 (u θ), p x ∈ frontier K := by rwa [hua]
  apply hre.congr
  filter_upwards [hre.continuousAt.tendsto.eventually_const_lt hpos,
    hline, hu.continuousAt.tendsto.eventually hmem] with t ht hreal hm
  apply huq t _ ht
  have heq : ((w t).re:ℂ) = w t := Complex.ext rfl hreal.symm
  change c + ((w t).re:ℂ) * Complex.exp ((t:ℂ) * Complex.I) ∈ frontier K
  rw [heq]
  unfold w
  rw [div_mul_cancel₀ _ (Complex.exp_ne_zero _), add_sub_cancel]
  exact hm

#print axioms analytic_radius_from_chart

/-- A single regular real analytic parametrization traverses the whole
boundary exactly once in the half-open period starting at angle zero. -/
theorem periodic_polar_curve
    (hcover : ∀ z ∈ frontier K, ∃ θ R : ℝ, 0 < R ∧
      c + (R:ℂ) * Complex.exp ((θ:ℂ) * Complex.I) = z)
    (ha : ∀ t, AnalyticAt ℝ r t) :
    ∃ γ : ℝ → ℂ, Function.Periodic γ (2*π) ∧ (∀ t, AnalyticAt ℝ γ t ∧ deriv γ t ≠ 0) ∧
      Set.range γ = frontier K ∧ Set.InjOn γ (Ico 0 (2*π)) := by
  have hper : Function.Periodic r (2 * π) := by
    intro t
    symm
    apply huq _ _ (hr t).1
    rw [← circleMap_zero, periodic_circleMap, circleMap_zero]
    exact (hr t).2
  refine ⟨fun t => c + circleMap 0 (r t) t, ?_, ?_, ?_, ?_⟩
  · intro t
    dsimp
    rw [hper t, periodic_circleMap]
  · intro t
    obtain ⟨hreg, hd⟩ := angular_polar_regular (ha t) (hr t).1
    refine ⟨analyticAt_const.fun_add hreg, ?_⟩
    rw [(hreg.differentiableAt.hasDerivAt.const_add c).deriv]
    exact hd
  · apply Set.Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      dsimp only
      rw [circleMap_zero]
      exact (hr t).2
    · intro z hz
      obtain ⟨θ,R,hR,he⟩ := hcover z hz
      have hrθ : R = r θ := huq θ R hR (he.symm ▸ hz)
      refine ⟨θ, ?_⟩
      dsimp only
      rw [circleMap_zero, ← hrθ, he]
  · intro x hx y hy he
    have he' : circleMap 0 (r x) x = circleMap 0 (r y) y := add_left_cancel he
    have heq := congrArg norm he'
    rw [norm_circleMap_zero, norm_circleMap_zero, abs_of_pos (hr x).1,
      abs_of_pos (hr y).1] at heq
    rw [heq] at he'
    exact injOn_circleMap_of_abs_sub_le' (hr y).1.ne' (by simp) hx hy he'

#print axioms periodic_polar_curve
end Wigner.Oval
