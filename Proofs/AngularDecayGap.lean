module
public import StripAbsorption

@[expose] public section

/-!
# Uniform gap for the strip criterion

Choose the allowed perturbation and the gap function before the body,
the analytic chart and the physical scale. The exterior quadrature
estimate gives a positive gap at each positive scale.
-/
noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Metric Wigner.Fock

theorem strip_uniform_gap {σ r R δ C L : ℝ} (hr : 0 < r) (hR : r < R)
    (hs : critical < σ) (hd : 0 < δ) (hC : 0 < C) (hL : 0 < L) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ d : ℝ → ℝ,
    (∀ h, 0 < h → 0 < d h) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ h, d h = 1/4 * (c * min h 1 * exp (-R^2/h))) ∧
    ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ ε₀ →
    ∀ {K U V W : Set ℂ} {a b : ℝ → ℝ} {A B : ℂ → ℂ} {G : ℂ → ℂ → ℂ},
    IsCompact K → (IsOpen U) → (angleBand σ ⊆ U) → (IsOpen V) → (Convex ℝ V) →
    (∀ x ∈ Icc (-R) R, closedBall (x : ℂ) (3 * δ) ⊆ V) →
    (∀ z ∈ V, closedBall z δ ⊆ W) →
    (AnalyticOnNhd ℂ (Function.uncurry G) (U ×ˢ W)) →
    (AnalyticOnNhd ℂ A U) → (AnalyticOnNhd ℂ B U) →
    (MapsTo A U V) → (MapsTo B U V) →
    (∀ z ∈ angleBand σ, ‖A z‖ ≤ r ∧ ‖B z‖ ≤ r ∧ ∀ y ∈ W, ‖G z y - 1‖ ≤ C * ε) →
    (∀ t : ℝ, A t = ↑(a t) ∧ B t = ↑(b t) ∧
      ‖A t + 1‖ ≤ L * ε ∧ ‖B t - 1‖ ≤ L * ε) →
    (∀ t, lineProjection t '' K ⊆ Icc (a t) (b t)) →
    (∀ t : ℝ, chordSlice K t =ᵐ[volume] (Ioc (a t) (b t)).indicator (fun u : ℝ =>
      2 * (↑(Real.sqrt ((u - a t) * (b t - u))) : ℂ) * G t u)) →
    (0 : ℂ) ∈ interior K →
    ∀ {h : ℝ}, 0 < h → ∀ f : WaveSpace,
      (∫ z in K, wignerLp h f f z).re ≤ (1 - d h) * ‖f‖^2 := by
  obtain ⟨τ,hτ,habs⟩ := strip_absorption hr hR hs
  obtain ⟨c,hc,hq⟩ := quadrature_coercive hr.le hR
  have hR' : 0 < R := hr.trans hR
  have herr : 0 < stripError R δ C := by unfold stripError; positivity
  refine ⟨min ((1/2)/L) (τ/stripError R δ C), by positivity,
    fun h => 1/4 * (c * min h 1 * exp (-R^2/h)), ?_, ⟨c,hc,fun _ => rfl⟩, ?_⟩
  · intro h hh
    dsimp
    positivity
  intro ε he hle K U V W a b A B G hk hU hband ho hV hinner houter hG ha hb ma mb
    hbound ht hp hch h0 h hh f
  rw [le_min_iff, le_div_iff₀ hL, le_div_iff₀ herr] at hle
  have hend : L * ε < 1 := by linarith only [hle.1]
  have hsmall : stripError R δ (C * ε) ≤ τ := by
    rw [show stripError R δ (C * ε) = ε * stripError R δ C by unfold stripError; ring]
    exact hle.2
  have hform := habs hk hd (mul_nonneg hC.le he) hsmall hU hband ho hV hinner houter hG
    ha hb ma mb hbound (fun t => ⟨(ht t).1,(ht t).2.1,(ht t).2.2.1.trans_lt hend,
      (ht t).2.2.2.trans_lt hend⟩) hp hch h0 hh f
  linarith only [hform, (hq hh f).1]

#print axioms strip_uniform_gap
end Wigner.Strip.Interior
