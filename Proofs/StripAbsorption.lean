module
public import AbsorbForm
public import ChartGerm

@[expose] public section
noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Metric Wigner.Fock

theorem strip_absorption {σ r R : ℝ} (hr : 0 < r) (hR : r < R) (hs : critical < σ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {K U V W : Set ℂ} {a b : ℝ → ℝ} {A B : ℂ → ℂ}
    {G : ℂ → ℂ → ℂ} {δ ε : ℝ},
    IsCompact K → 0 < δ → 0 ≤ ε → stripError R δ ε ≤ τ →
    (IsOpen U) → (angleBand σ ⊆ U) → (IsOpen V) → (Convex ℝ V) →
    (∀ x ∈ Icc (-R) R, closedBall (x : ℂ) (3 * δ) ⊆ V) →
    (∀ z ∈ V, closedBall z δ ⊆ W) →
    (AnalyticOnNhd ℂ (Function.uncurry G) (U ×ˢ W)) →
    (AnalyticOnNhd ℂ A U) → (AnalyticOnNhd ℂ B U) →
    (MapsTo A U V) → (MapsTo B U V) →
    (∀ z ∈ angleBand σ, ‖A z‖ ≤ r ∧ ‖B z‖ ≤ r ∧ ∀ y ∈ W, ‖G z y - 1‖ ≤ ε) →
    (∀ t : ℝ, A t = ↑(a t) ∧ B t = ↑(b t) ∧ ‖A t + 1‖ < 1 ∧ ‖B t - 1‖ < 1) →
    (∀ t, lineProjection t '' K ⊆ Icc (a t) (b t)) →
    (∀ t : ℝ, chordSlice K t =ᵐ[volume] (Ioc (a t) (b t)).indicator (fun u : ℝ =>
      2 * (↑(Real.sqrt ((u - a t) * (b t - u))) : ℂ) * G t u)) →
    (0 : ℂ) ∈ interior K →
    ∀ {h : ℝ} (hh : 0 < h) (f : WaveSpace),
      (∫ z in K, wignerLp h f f z).re + 1/4 * quadratureTail hh r f ≤ ‖f‖^2 := by
  obtain ⟨τ,hτ,htop,habs⟩ := absorb_form hr hR hs
  refine ⟨τ,hτ,?_⟩
  intro K U V W a b A B G δ ε hk hd he hsmall hU hband ho hV hinner houter hG ha hb ma mb
    hbound ht hp hc h0 h hh f
  have hσ : 0 < σ := lt_trans (show 0 < critical by exact half_pos (Real.log_pos (by norm_num : (1:ℝ) < 2))) hs
  have hdata := chart_germ hk h0 hσ hr hR hd he hU hband ho hV hinner houter hG ha hb ma mb
    hbound ht hp hc
  have hcomp := chart_assembly hk hσ hr hR hd he (hsmall.trans htop) hU hband ho hV
    hinner houter hG ha hb ma mb hbound ht hp hc hh
  have htU (t : ℝ) : (t : ℂ) ∈ U := hband (by simpa [angleBand] using hσ.le)
  have hvw : V ⊆ W := fun z h => houter z h (mem_closedBall_self hd.le)
  have hx (x : ℝ) (h : |x| ≤ R) : closedBall (x : ℂ) δ ⊆ V :=
    (closedBall_subset_closedBall (by linarith : δ ≤ 3 * δ)).trans (hinner x (abs_le.mp h))
  have hz := disk_continuation (hr.trans hR) hd hU htU ho hV hx (hG.mono (prod_mono Subset.rfl hvw))
    ha hb ma mb (fun t => ⟨(ht t).1, (ht t).2.1⟩) hdata.2.2
  obtain ⟨T,hT,_,hsplit⟩ := hcomp.2
  exact habs hsmall hdata.1 hdata.2.1 (fun z h => hz z h.le) hcomp.1 hh hT f _ (hsplit f)

#print axioms strip_absorption
end Wigner.Strip.Interior
