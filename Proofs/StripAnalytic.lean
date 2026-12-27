module
public import StripForm
public import AverageBound
public import RealChart

@[expose] public section

/-!
The analytic strip comparison on physical Schwartz tests. Direction-local
analytic charts supply continuity of the correction on the closed strip.
The same correction has a uniform diagonal bound.
-/

noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Wigner.Fock
open scoped SchwartzMap

variable {r R δ ε : ℝ} {K : Set ℂ} {a b : ℝ → ℝ} {g : ℝ → ℂ → ℂ}

theorem strip_analytic
    (hk : IsCompact K)
    (hc : ∀ t, ∃ V W, RampChart R δ ε V W K t (a t) (b t) (g t))
    (hp : ∀ t, lineProjection t '' K ⊆ Icc (a t) (b t))
    (charts : ∀ t : ℝ, ∃ (U V : Set ℂ) (G : ℂ → ℂ → ℂ) (A B : ℂ → ℂ),
      IsOpen U ∧ IsOpen V ∧ Convex ℝ V ∧
      AnalyticOnNhd ℂ (Function.uncurry G) (U ×ˢ V) ∧
      AnalyticOnNhd ℂ A U ∧ AnalyticOnNhd ℂ B U ∧ MapsTo A U V ∧ MapsTo B U V ∧
      (t : ℂ) ∈ U ∧ (∀ x : ℝ, |x| ≤ R → (x : ℂ) ∈ V) ∧
      ∀ᶠ s : ℝ in 𝓝 t, EqOn (G s) (g s) V ∧ A s = ↑(a s) ∧ B s = ↑(b s))
    (hsmall : stripError R δ ε ≤ 1/2)
    (ha : ∀ t, -r ≤ a t) (hb : ∀ t, b t ≤ r)
    {h : ℝ} (hh : 0 < h) (f : 𝓢(ℝ, ℂ)) :
    averagedPair (cutGamma R a b g) hh f + 1/2 * averagedPair (tailMask r) hh f ≤
      ‖f.toLp 2 (volume : Measure ℝ)‖ ^ 2 - (∫ z in K, wigner h f f z.re z.im).re ∧
    |averagedPair (cutGamma R a b g) hh f| ≤
      stripError R δ ε * ‖f.toLp 2 (volume : Measure ℝ)‖ ^ 2 := by
  have hf := interiorF_continuousOn_local charts
  have hG (p : ℝ × ℝ) : ‖cutGamma R a b g p‖ ≤ stripError R δ ε := by
    obtain ⟨_, _, ht⟩ := hc p.1
    exact ht.gamma_bound p.2
  exact ⟨strip_schwartz hk hc hp hf hsmall ha hb hh f,
    average_bound (gamma_measurable hf) hG hh f⟩

#print axioms strip_analytic
end Wigner.Strip.Interior
