module
public import OvalFlatTransfer
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-! The first nonzero coefficient of a finite analytic flat graph. -/
noncomputable section
namespace Wigner.Oval
open Real Filter Set Topology MeasureTheory Wigner.Fock
open scoped Pointwise SchwartzMap

/-- A nonnegative analytic trace with vanishing
second derivative and finite order has a positive even first term
of order at least four. -/
theorem analytic_flat_order {f : ℝ → ℝ} (ha : AnalyticAt ℝ f 0)
    (hf : ∀ᶠ x in 𝓝 0, 0 ≤ f x) (hf0 : f 0 = 0)
    (hf2 : deriv (deriv f) 0 = 0)
    (hn : ¬ ∀ᶠ x in 𝓝 0, f x = 0) :
    ∃ k : ℕ, 4 ≤ k ∧ Even k ∧ ∃ g : ℝ → ℝ,
      AnalyticAt ℝ g 0 ∧ 0 < g 0 ∧ ∀ᶠ x in 𝓝 0, f x = g x*x^k := by
  obtain ⟨k,g,hg,hg0,hpow⟩ := ha.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  have he : f =ᶠ[𝓝 0] fun x => x^k * g x := by
    simpa only [Filter.EventuallyEq,sub_zero,smul_eq_mul] using hpow
  have hp : 0 < g 0 := by
    by_contra! h
    have hh := hg.continuousAt.eventually_lt continuousAt_const (lt_of_le_of_ne h hg0)
    have H : ∀ᶠ x : ℝ in 𝓝[>] 0, False := by
      filter_upwards [self_mem_nhdsWithin,hf.filter_mono nhdsWithin_le_nhds,
        he.filter_mono nhdsWithin_le_nhds,hh.filter_mono nhdsWithin_le_nhds]
        with x hx hfx hex hgx
      rw [hex] at hfx
      exact (not_lt_of_ge hfx) (mul_neg_of_pos_of_neg (pow_pos hx _) hgx)
    exact H.exists.choose_spec
  have hk : Even k := by
    by_contra h
    have hk : Odd k := Nat.not_even_iff_odd.mp h
    have hh := continuousAt_const.eventually_lt hg.continuousAt hp
    have H : ∀ᶠ x : ℝ in 𝓝[<] 0, False := by
      filter_upwards [self_mem_nhdsWithin,hf.filter_mono nhdsWithin_le_nhds,
        he.filter_mono nhdsWithin_le_nhds,hh.filter_mono nhdsWithin_le_nhds]
        with x hx hfx hex hgx
      have hx' : x < 0 := hx
      have hpow : x^k < 0 := by
        simpa only [neg_neg,hk.neg_pow] using neg_neg_of_pos (pow_pos (neg_pos.mpr hx') k)
      rw [hex] at hfx
      exact (not_lt_of_ge hfx) (mul_neg_of_neg_of_pos hpow hgx)
    exact H.exists.choose_spec
  refine ⟨k,?_,hk,g,hg,hp,he.mono fun _ h => h.trans (mul_comm _ _)⟩
  by_contra! hsmall
  have hk' : k = 0 ∨ k = 2 := by
    obtain ⟨j,hj⟩ := hk
    omega
  rcases hk' with rfl | rfl
  · exact hg0 (by simpa using he.eq_of_nhds.symm.trans hf0)
  · have hd : deriv f =ᶠ[𝓝 0] fun x => (2*x)*g x+x^2*deriv g x := by
      refine he.deriv.trans ?_
      filter_upwards [hg.eventually_analyticAt] with x hx
      have hh := ((hasDerivAt_id x).pow 2).mul hx.differentiableAt.hasDerivAt
      change HasDerivAt (fun y : ℝ => y^2*g y) (2*x^1*1*g x+x^2*deriv g x) x at hh
      change deriv (fun y : ℝ => y^2*g y) x = _
      rw [hh.deriv]
      ring
    have hder : HasDerivAt (fun x => (2*x)*g x+x^2 * deriv g x) (2*g 0) 0 := by
      convert (((hasDerivAt_id (0:ℝ)).const_mul 2).mul hg.differentiableAt.hasDerivAt).add
        (((hasDerivAt_id (0:ℝ)).pow 2).mul hg.deriv.differentiableAt.hasDerivAt) using 1
      · funext x
        simp [id]
      · simp [id]
    rw [hd.deriv_eq,hder.deriv] at hf2
    linarith

/-- Convert the local finite-order analytic boundary to the exact contact
hypothesis of the physical flat blowup. -/
theorem exists_even_contactGraph {K : Set ℂ} {w : ℂ} {t : ℝ} {f : ℝ → ℝ}
    (hchart : ∀ᶠ z : ℂ in 𝓝 0, w + Wigner.Fock.planeRotation t z ∈ K ↔ f z.re ≤ z.im)
    (ha : AnalyticAt ℝ f 0) (hf : ∀ᶠ x in 𝓝 0, 0 ≤ f x) (hf0 : f 0 = 0)
    (hf2 : deriv (deriv f) 0 = 0)
    (hn : ¬ ∀ᶠ x in 𝓝 0, f x = 0) :
    ∃ k : ℕ, 4 ≤ k ∧ Even k ∧ ∃ g : ℝ → ℝ, 0 < g 0 ∧ HasContactGraph K w t k g := by
  obtain ⟨k,hk,hke,g,hg,hg0,he⟩ := analytic_flat_order ha hf hf0 hf2 hn
  refine ⟨k,hk,hke,g,hg0,hg.continuousAt,?_⟩
  have hr : Tendsto Complex.re (𝓝 0) (𝓝 0) := by
    simpa using (Complex.continuous_re.continuousAt (x := (0:ℂ))).tendsto
  filter_upwards [hchart,hr.eventually he] with z hz he
  rw [← he]
  exact hz

/-- An exponential bound along a progression makes the polynomial subgraph
of any nontrivial finite analytic flat chart nonnegative on Schwartz tests. -/
theorem analytic_flat_subgraph_progression {K : Set ℂ} (hK : IsCompact K)
    {w : ℂ} {t : ℝ} {f : ℝ → ℝ}
    (hchart : ∀ᶠ z : ℂ in 𝓝 0, w + planeRotation t z ∈ K ↔ f z.re ≤ z.im)
    (ha : AnalyticAt ℝ f 0) (hf : ∀ᶠ x in 𝓝 0, 0 ≤ f x) (hf0 : f 0 = 0)
    (hf2 : deriv (deriv f) 0 = 0) (hn : ¬ ∀ᶠ x in 𝓝 0, f x = 0)
    {a b c C : ℝ} (hA : 0 < a) (hc : 0 < c)
    (hb : ∀ᶠ n : ℕ in atTop,
      localizationExcess (h := 1) zero_lt_one (hK.smul (√(a*n+b))) ≤ C * exp (-c*n)) :
    ∃ k : ℕ, 4 ≤ k ∧ Even k ∧ ∃ A : ℝ, 0 < A ∧
      ∀ u : 𝓢(ℝ,ℂ), 0 ≤ (∫ z in {z : ℂ | z.im < A*z.re^k}, wigner 1 u u z.re z.im).re := by
  obtain ⟨k,hk,hke,g,hg,hG⟩ := exists_even_contactGraph hchart ha hf hf0 hf2 hn
  exact ⟨k,hk,hke,g 0,hg,flat_subgraph_progression hK (by omega) hG hA hc hb⟩

#print axioms analytic_flat_order
#print axioms exists_even_contactGraph
#print axioms analytic_flat_subgraph_progression
end Wigner.Oval
