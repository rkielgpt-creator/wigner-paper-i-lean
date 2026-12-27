module
public import PhysicalSpectrum
public import AngularDecayGap

@[expose] public section

/-! The positive spectral conclusion, uniform on the physical chord chart class. -/
noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Metric Wigner.Fock

theorem strip_spectral_gap {σ r R δ C L : ℝ} (hr : 0 < r) (hR : r < R)
    (hs : critical < σ) (hd : 0 < δ) (hC : 0 < C) (hL : 0 < L) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ d : ℝ → ℝ,
    (∀ h, 0 < h → 0 < d h) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ h, d h = 1/4 * (c * min h 1 * exp (-R^2/h))) ∧
    ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ ε₀ →
    ∀ {K U V W : Set ℂ} {a b : ℝ → ℝ} {A B : ℂ → ℂ} {G : ℂ → ℂ → ℂ},
    ∀ (hk : IsCompact K), (IsOpen U) → (angleBand σ ⊆ U) → (IsOpen V) → (Convex ℝ V) →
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
    ∀ {h : ℝ} (hh : 0 < h),
      IsSelfAdjoint (localization hh hk) ∧
      spectrum ℂ (localization hh hk) =
        (algebraMap ℝ ℂ) '' spectrum ℝ (localization hh hk) ∧
      (spectrum ℝ (localization hh hk)).Nonempty ∧
      sSup (spectrum ℝ (localization hh hk)) ≤ 1 - d h := by
  obtain ⟨ε₀,he₀,d,hdp,hde,hq⟩ := strip_uniform_gap hr hR hs hd hC hL
  refine ⟨ε₀,he₀,d,hdp,hde,?_⟩
  intro ε he hle K U V W a b A B G hk hU hband ho hV hinner houter hG ha hb ma mb
    hbound ht hp hch h0 h hh
  exact ⟨localization_selfAdjoint hk hh, localization_spectrum hk hh
    (hq he hle hk hU hband ho hV hinner houter hG ha hb ma mb hbound ht hp hch h0 hh)⟩

#print axioms strip_spectral_gap
end Wigner.Strip.Interior
