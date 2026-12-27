module
public import PhysicalChart

@[expose] public section

/-! From the common angular chart and real geometry to bp:split and bp:angular. -/
noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Metric Wigner.Fock

theorem chart_assembly {K U V W : Set ℂ} {a b : ℝ → ℝ} {A B : ℂ → ℂ}
    {G : ℂ → ℂ → ℂ} {σ r R δ ε : ℝ}
    (hk : IsCompact K) (hσ : 0 < σ) (hr : 0 < r) (hR : r < R) (hd : 0 < δ)
    (he : 0 ≤ ε) (hsmall : stripError R δ ε ≤ 1/2)
    (hU : IsOpen U) (hband : angleBand σ ⊆ U) (ho : IsOpen V) (hV : Convex ℝ V)
    (hinner : ∀ x ∈ Icc (-R) R, closedBall (x : ℂ) (3 * δ) ⊆ V)
    (houter : ∀ z ∈ V, closedBall z δ ⊆ W)
    (hG : AnalyticOnNhd ℂ (Function.uncurry G) (U ×ˢ W))
    (ha : AnalyticOnNhd ℂ A U) (hb : AnalyticOnNhd ℂ B U)
    (ma : MapsTo A U V) (mb : MapsTo B U V)
    (hbound : ∀ z ∈ angleBand σ, ‖A z‖ ≤ r ∧ ‖B z‖ ≤ r ∧ ∀ y ∈ W, ‖G z y - 1‖ ≤ ε)
    (ht : ∀ t : ℝ, A t = ↑(a t) ∧ B t = ↑(b t) ∧ ‖A t + 1‖ < 1 ∧ ‖B t - 1‖ < 1)
    (hp : ∀ t, lineProjection t '' K ⊆ Icc (a t) (b t))
    (hc : ∀ t : ℝ, chordSlice K t =ᵐ[volume] (Ioc (a t) (b t)).indicator (fun u : ℝ =>
      2 * (↑(Real.sqrt ((u - a t) * (b t - u))) : ℂ) * G t u))
    {h : ℝ} (hh : 0 < h) :
    let w := cutGamma R a b (fun t => G t)
    (∀ ρ : ℝ, ∀ j : ℤ, ‖angularCoeff (ridgeAverage w) ρ j‖ ≤
      stripError R δ ε * exp (-σ * |(j : ℝ)|)) ∧
    ∃ T : WaveSpace →L[ℂ] WaveSpace, Represents h (ridgeAverage w) T ∧
      ‖T‖ ≤ stripError R δ ε ∧ ∀ f : WaveSpace,
      (inner ℂ f (T f)).re + 1/2 * quadratureTail hh r f ≤
        ‖f‖^2 - (∫ z in K, wignerLp h f f z).re := by
  let g := fun t : ℝ => G t
  have htB (t : ℝ) : (t : ℂ) ∈ angleBand σ := by simpa [angleBand] using hσ.le
  have htU (t : ℝ) := hband (htB t)
  have hor (t : ℝ) : 0 ∈ Ioo (a t) (b t) := by
    obtain ⟨h1,h2,h3,h4⟩ := ht t
    rw [h1, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_lt] at h3
    rw [h2, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_lt] at h4
    exact ⟨by linarith, by linarith⟩
  have hm (t : ℝ) : -r ≤ a t ∧ b t ≤ r := by
    obtain ⟨h1,h2,_⟩ := hbound t (htB t)
    rw [(ht t).1, Complex.norm_real, Real.norm_eq_abs, abs_le] at h1
    rw [(ht t).2.1, Complex.norm_real, Real.norm_eq_abs, abs_le] at h2
    exact ⟨h1.1,h2.2⟩
  have hvw : V ⊆ W := fun z hz => houter z hz (mem_closedBall_self hd.le)
  have hx (x : ℝ) (hx : |x| ≤ R) : (x : ℂ) ∈ V :=
    hinner x (abs_le.mp hx) (mem_closedBall_self (by positivity))
  have charts (t : ℝ) : ∃ V W, RampChart R δ ε V W K t (a t) (b t) (g t) := by
    have gl : AnalyticOnNhd ℂ (g t) W :=
      (hG.curry_right (x := (t : ℂ))).mono (fun _ hy => ⟨htU t, hy⟩)
    have hl := (neg_le_neg hR.le).trans (hm t).1
    have hu := (hm t).2.trans hR.le
    refine ⟨V,W,hr.trans hR,hd,he,hV,ho,hinner,houter,hl,
      (hor t).1.trans (hor t).2,hu,gl,(hbound t (htB t)).2.2,
      chord_factor_real hk.measurableSet ?_ (hc t),hc t⟩
    exact gl.continuousOn.comp Complex.continuous_ofReal.continuousOn
      (fun y hy => hvw (hx y (abs_le.mpr ⟨hl.trans hy.1.le, hy.2.le.trans hu⟩)))
  constructor
  · exact angularCoeff_cutGamma_chart hσ.le (hr.trans hR) hd he hU hband ho hV
      (fun x hw => (closedBall_subset_closedBall (by linarith : δ ≤ 3 * δ)).trans
        (hinner x (abs_le.mp hw))) houter hG ha hb ma mb
      (fun z hz => ⟨(hbound z hz).1.trans hR.le, (hbound z hz).2.1.trans hR.le,
        (hbound z hz).2.2⟩) (fun t => ⟨fun _ _ => rfl, (ht t).1, (ht t).2.1⟩)
      (cutGamma_periodic charts hor)
  · exact strip_operator hk charts hp
      (fun t => ⟨U,V,G,A,B,hU,ho,hV,hG.mono (prod_mono Subset.rfl hvw),ha,hb,ma,mb,
        htU t,hx,Eventually.of_forall fun s => ⟨fun _ _ => rfl, (ht s).1, (ht s).2.1⟩⟩)
      hsmall (fun t => (hm t).1) (fun t => (hm t).2) hh

#print axioms chart_assembly
end Wigner.Strip.Interior
