module
public import WignerRateIntegratedForm
public import ChartGerm
public import DiskContinuation

@[expose] public section

/-!
Paper I, p.31, final absorption on the original physical chord chart.
The coefficient of the original positive exterior form is absorbed before
the remaining scalar error is compared with exp(-g/h).
-/
noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Metric Wigner.Fock

theorem rate_absorb_form {v σ r R g : ℝ} (hr : 1 ≤ r) (hR : r < R)
    (hv : 0 < v) (hvc : v < critical) (hσ : v < σ)
    (hg : g < Wigner.Fock.Rate.gamma v) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1/2 ∧ ∀ {w : ℝ × ℝ → ℂ} {M : ℝ}, M ≤ τ →
      Measurable w → (∀ p, ‖w p‖ ≤ M) →
      (∀ z : ℂ, ‖z‖ < R → ridgeAverage w z = 0) →
      (∀ ρ : ℝ, ∀ j : ℤ, ‖angularCoeff (ridgeAverage w) ρ j‖ ≤ M*exp (-σ*|(j:ℝ)|)) →
      ∀ {h : ℝ} (hh : 0 < h) {G : WaveSpace →L[ℂ] WaveSpace},
      Represents h (ridgeAverage w) G → ∀ f : WaveSpace, ∀ x : ℝ,
      (inner ℂ f (G f)).re + 1/2 * quadratureTail hh r f ≤ ‖f‖^2 - x →
      x ≤ (1+exp (-g/h))*‖f‖^2 := by
  obtain ⟨C,hC,H⟩ := rate_angular_form_represented hr hR hv hvc hσ hg
  refine ⟨min (1/2) ((1/4)/C),by positivity,min_le_left _ _,?_⟩
  intro w M hsmall hw hm hz hdec h hh G hT f x hsplit
  have hbnd := H hw hm hz hdec hh hT f
  obtain ⟨c,hc,hq⟩ := quadrature_coercive (zero_le_one.trans hr) hR
  have h0 : 0 ≤ quadratureTail hh r f := le_trans (by positivity) (hq hh f).1
  have h0' : 0 ≤ rateQuadrature hh g r f := by
    unfold rateQuadrature
    exact add_nonneg h0 (by positivity)
  have hcst : C*M ≤ 1/4 := by
    rw [mul_comm,←le_div_iff₀ hC]
    exact (le_min_iff.mp hsmall).2
  have hb := hbnd.trans (mul_le_mul_of_nonneg_right hcst h0')
  have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans hb)).1
  unfold rateQuadrature at hre
  have hex : 0 ≤ exp (-g/h)*‖f‖^2 := by positivity
  linarith only [hsplit,hre,h0,hex]

theorem rate_strip_absorption {v σ r R g : ℝ} (hr : 1 ≤ r) (hR : r < R)
    (hv : 0 < v) (hvc : v < critical) (hσ : v < σ)
    (hg : g < Wigner.Fock.Rate.gamma v) :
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
      (∫ z in K, wignerLp h f f z).re ≤ (1+exp (-g/h))*‖f‖^2 := by
  obtain ⟨τ,hτ,htop,habs⟩ := rate_absorb_form hr hR hv hvc hσ hg
  refine ⟨τ,hτ,?_⟩
  intro K U V W a b A B G δ ε hk hd he hsmall hU hband ho hV hinner houter hG ha hb ma mb
    hbound ht hp hc h0 h hh f
  have hσ₀ : 0 < σ := hv.trans hσ
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hdata := chart_germ hk h0 hσ₀ hr₀ hR hd he hU hband ho hV hinner houter hG ha hb ma mb
    hbound ht hp hc
  have hcomp := chart_assembly hk hσ₀ hr₀ hR hd he (hsmall.trans htop) hU hband ho hV
    hinner houter hG ha hb ma mb hbound ht hp hc hh
  have htU (t : ℝ) : (t : ℂ) ∈ U := hband (by simpa [angleBand] using hσ₀.le)
  have hvw : V ⊆ W := fun z h => houter z h (mem_closedBall_self hd.le)
  have hx (x : ℝ) (h : |x| ≤ R) : closedBall (x : ℂ) δ ⊆ V :=
    (closedBall_subset_closedBall (by linarith : δ ≤ 3 * δ)).trans (hinner x (abs_le.mp h))
  have hz := disk_continuation (hr₀.trans hR) hd hU htU ho hV hx (hG.mono (prod_mono Subset.rfl hvw))
    ha hb ma mb (fun t => ⟨(ht t).1, (ht t).2.1⟩) hdata.2.2
  obtain ⟨T,hT,_,hsplit⟩ := hcomp.2
  exact habs hsmall hdata.1 hdata.2.1 (fun z h => hz z h.le) hcomp.1 hh hT f _ (hsplit f)


/-- The allowed error is chosen once, uniformly in all positive h. -/
theorem rate_strip_uniform_bound {v σ r R δ C L g : ℝ} (hr : 1 ≤ r) (hR : r < R)
    (hv : 0 < v) (hvc : v < critical) (hσ : v < σ)
    (hg : g < Wigner.Fock.Rate.gamma v) (hd : 0 < δ) (hC : 0 < C) (hL : 0 < L) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ ε₀ →
    ∀ {K U V W : Set ℂ} {a b : ℝ → ℝ} {A B : ℂ → ℂ} {G : ℂ → ℂ → ℂ},
    IsCompact K → (IsOpen U) → (angleBand σ ⊆ U) → (IsOpen V) → (Convex ℝ V) →
    (∀ x ∈ Icc (-R) R, closedBall (x:ℂ) (3*δ) ⊆ V) →
    (∀ z ∈ V, closedBall z δ ⊆ W) →
    (AnalyticOnNhd ℂ (Function.uncurry G) (U ×ˢ W)) →
    (AnalyticOnNhd ℂ A U) → (AnalyticOnNhd ℂ B U) →
    (MapsTo A U V) → (MapsTo B U V) →
    (∀ z ∈ angleBand σ, ‖A z‖ ≤ r ∧ ‖B z‖ ≤ r ∧ ∀ y ∈ W, ‖G z y - 1‖ ≤ C*ε) →
    (∀ t : ℝ, A t = ↑(a t) ∧ B t = ↑(b t) ∧
      ‖A t+1‖ ≤ L*ε ∧ ‖B t-1‖ ≤ L*ε) →
    (∀ t, lineProjection t '' K ⊆ Icc (a t) (b t)) →
    (∀ t : ℝ, chordSlice K t =ᵐ[volume] (Ioc (a t) (b t)).indicator (fun u : ℝ =>
      2 * (↑(Real.sqrt ((u-a t)*(b t-u))) : ℂ) * G t u)) →
    (0:ℂ) ∈ interior K →
    ∀ {h : ℝ}, 0 < h → ∀ f : WaveSpace,
      (∫ z in K, wignerLp h f f z).re ≤ (1+exp (-g/h))*‖f‖^2 := by
  obtain ⟨τ,hτ,habs⟩ := rate_strip_absorption hr hR hv hvc hσ hg
  have hR' : 0 < R := (zero_lt_one.trans_le hr).trans hR
  have herr : 0 < stripError R δ C := by unfold stripError; positivity
  refine ⟨min ((1/2)/L) (τ/stripError R δ C),by positivity,?_⟩
  intro ε he hle K U V W a b A B G hk hU hband ho hV hinner houter hG ha hb ma mb
    hbound ht hp hch h0 h hh f
  rw [le_min_iff,le_div_iff₀ hL,le_div_iff₀ herr] at hle
  have hend : L*ε < 1 := by linarith only [hle.1]
  have hsmall : stripError R δ (C*ε) ≤ τ := by
    rw [show stripError R δ (C*ε)=ε*stripError R δ C by unfold stripError;ring]
    exact hle.2
  exact habs hk hd (mul_nonneg hC.le he) hsmall hU hband ho hV hinner houter hG
    ha hb ma mb hbound (fun t => ⟨(ht t).1,(ht t).2.1,
      (ht t).2.2.1.trans_lt hend,(ht t).2.2.2.trans_lt hend⟩) hp hch h0 hh f

#print axioms rate_absorb_form
#print axioms rate_strip_absorption
#print axioms rate_strip_uniform_bound
end Wigner.Strip.Interior
