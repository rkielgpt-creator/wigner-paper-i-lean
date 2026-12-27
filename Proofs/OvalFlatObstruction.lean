module
public import OvalFlatContact
public import OvalDiscreteExcessConverse
public import OvalRealCriterion

@[expose] public section

/-! The remaining polynomial obstruction in the discrete planar converse. -/
noncomputable section
namespace Wigner.Oval
open Real Filter Set Topology MeasureTheory Wigner.Fock
open scoped Pointwise SchwartzMap

variable {K : Set ℂ}
variable (hK : IsCompact K) (hConv : Convex ℝ K) (hInt : (interior K).Nonempty)
variable {a b c C : ℝ} (ha : 0 < a) (hc : 0 < c)
variable (hE : ∀ᶠ n : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
      (hK.smul (√(a*(n:ℝ)+b))) ≤ C*exp (-c*(n:ℝ)))

include hConv hInt ha hc hE in
theorem regular_arcs_of_discrete_excess : HasRegularAnalyticArcs K := by
  intro P hP
  obtain ⟨p,hp,hr,_⟩ := analytic_frontier_of_discrete_excess hK hConv hInt ha hc hE P hP
  exact ⟨p,π,hp,hr.self_of_nhds.1,hr.self_of_nhds.2.1,hr.mono fun _ h => h.2.2⟩

include hConv hInt ha hc hE in
theorem flat_contact_of_discrete_excess (hflat : ¬ RealAnalyticFrontier K) :
    ∃ P ∈ frontier K, ∃ (t : ℝ) (k : ℕ), 4 ≤ k ∧ Even k ∧
      ∃ g : ℝ → ℝ, 0 < g 0 ∧ HasContactGraph K P t k g := by
  exact (regular_arcs_of_discrete_excess hK hConv hInt ha hc hE).exists_flat_contact
    hK hConv hInt hflat

include hConv hInt ha hc hE in
/-- Failure of nonzero turning under the progression estimate would give
a polynomial subgraph with nonnegative Wigner integrals on every Schwartz test. -/
theorem polynomial_subgraph_nonneg_of_discrete_excess (hflat : ¬ RealAnalyticFrontier K) :
    ∃ k : ℕ, 4 ≤ k ∧ Even k ∧ ∃ A : ℝ, 0 < A ∧
      ∀ u : 𝓢(ℝ,ℂ), 0 ≤ (∫ z in {z : ℂ | z.im < A*z.re^k}, wigner 1 u u z.re z.im).re := by
  obtain ⟨_,_,_,k,hk,he,g,hg,hG⟩ := flat_contact_of_discrete_excess hK hConv hInt ha hc hE hflat
  exact ⟨k,hk,he,g 0,hg,flat_subgraph_progression hK (by omega) hG ha hc hE⟩

variable (hneg : ∀ k : ℕ, 4 ≤ k → Even k → ∀ A : ℝ, 0 < A →
    ∃ u : 𝓢(ℝ,ℂ), (∫ z in {z : ℂ | z.im < A*z.re^k}, wigner 1 u u z.re z.im).re < 0)

include hConv hInt ha hc hE hneg in
theorem realAnalyticFrontier_of_discrete_excess_of_negative_subgraph :
    RealAnalyticFrontier K := by
  by_contra hflat
  obtain ⟨k,hk,he,A,hA,hpos⟩ :=
    polynomial_subgraph_nonneg_of_discrete_excess hK hConv hInt ha hc hE hflat
  obtain ⟨u,hu⟩ := hneg k hk he A hA
  exact (not_lt_of_ge (hpos u)) hu

include hConv hInt ha hneg in
/-- Conditional equivalence for each fixed affine progression. The separate
negative-test assertion is an explicit hypothesis. -/
theorem discrete_excess_iff_realAnalyticFrontier_of_negative_subgraph (b : ℝ) :
    (∃ c C : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
      (hK.smul (√(a*(n:ℝ)+b))) ≤ C*exp (-c*(n:ℝ))) ↔ RealAnalyticFrontier K := by
  constructor
  · rintro ⟨c,C,hc,hE⟩
    exact realAnalyticFrontier_of_discrete_excess_of_negative_subgraph hK hConv hInt ha hc hE hneg
  · intro hf
    obtain ⟨B,d,_,hd,h⟩ := real_analytic_oval_dilates_progression hK hConv hInt hf ha b
    exact ⟨d,B,hd,h.mono fun _ hn => hn.2⟩

#print axioms regular_arcs_of_discrete_excess
#print axioms flat_contact_of_discrete_excess
#print axioms polynomial_subgraph_nonneg_of_discrete_excess
#print axioms realAnalyticFrontier_of_discrete_excess_of_negative_subgraph
#print axioms discrete_excess_iff_realAnalyticFrontier_of_negative_subgraph
end Wigner.Oval
