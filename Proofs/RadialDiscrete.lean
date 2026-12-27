module
public import RadialGlobal
public import RadialTransverse
public import RadialRays
public import RadialChart

@[expose] public section

/-! Paper I, Theorem 6.2, with a global regular parametrization. -/
noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology MeasureTheory Wigner.Fock
open scoped Pointwise

theorem periodic_frontier_of_discrete_excess {K : Set ℂ}
    (hK : IsCompact K) (hConv : Convex ℝ K) (hInt : (interior K).Nonempty)
    {a b c C : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hE : ∀ᶠ n : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
      (hK.smul (√(a*(n:ℝ)+b))) ≤ C*exp (-c*(n:ℝ))) :
    ∃ γ : ℝ → ℂ, Function.Periodic γ (2*π) ∧ (∀ t, AnalyticAt ℝ γ t ∧ deriv γ t ≠ 0) ∧
      Set.range γ = frontier K ∧ Set.InjOn γ (Ico 0 (2*π)) := by
  obtain ⟨o,ho⟩ := hInt
  have hun := unique_frontier_radius hK hConv ho
  choose r hr using fun t => (hun t).exists
  have heq (t s : ℝ) (hs : 0 < s)
      (h : o + (s:ℂ) * Complex.exp ((t:ℂ) * Complex.I) ∈ frontier K) :
      s = r t := (hun t).unique ⟨hs,h⟩ (hr t)
  refine periodic_polar_curve hr heq (fun z hz => frontier_polar ho hz) ?_
  intro θ
  obtain ⟨p,hp,hreg,_⟩ := analytic_frontier_of_discrete_excess
    hK hConv ⟨o,ho⟩ ha hc hE _ (hr θ).2
  obtain ⟨han,hd,_⟩ := hreg.self_of_nhds
  have hf := hreg.mono fun _ h => h.2.2
  have ht := radial_transverse hConv ho han hd hf
  obtain ⟨u,hu,he,hl⟩ := local_ray_chart han ht (hr θ).1 hp
  exact analytic_radius_from_chart hr heq han hp hf hu he hl

#print axioms periodic_frontier_of_discrete_excess
end Wigner.Oval
