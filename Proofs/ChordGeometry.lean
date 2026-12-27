module
public import ChordPhysical
public import ChordBody
public import ChordChart

@[expose] public section

/-!
# A physical angular chart for a convex radial body

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team, following the bounded
planar team's strip.tex at 5c22cd01, lines 68-131. Convexity is still a
separate premise. The projection endpoints and the physical slice are
conclusions. The analytic input is uniform in the direction.
-/
open Set Metric MeasureTheory Wigner.Fock
noncomputable section
namespace Wigner.Strip.Chord

set_option maxHeartbeats 1500000 in
theorem radial_physical_chart {σ η s : ℝ} (hσ : 0 < σ) (hη : 0 < η) (hs : σ + η < s) :
    let U := {t : ℂ | |t.im| < σ}
    ∃ (V W : Set ℂ) (r R δ K C e : ℝ), 1 < r ∧ r < R ∧ 0 < δ ∧
      IsOpen V ∧ Convex ℝ V ∧ IsOpen W ∧ Bornology.IsBounded W ∧
      (∀ x ∈ Icc (-R) R, closedBall (x : ℂ) (3 * δ) ⊆ V) ∧
      (∀ z ∈ V, closedBall z δ ⊆ W) ∧ 0 < K ∧ 0 < C ∧ 0 < e ∧
      ∀ {ε : ℝ} {f : ℂ → ℂ}, 0 ≤ ε → ε < e →
      Function.Periodic f (2 * Real.pi) →
      AnalyticOnNhd ℂ f {z : ℂ | |z.im| < s} →
      (∀ z : ℂ, |z.im| < s → ‖f z - 1‖ ≤ ε) →
      (∀ u : ℝ, (f u).im = 0) → Convex ℝ (radialBody f) →
      IsCompact (radialBody f) ∧ (0 : ℂ) ∈ interior (radialBody f) ∧
      ∃ (A B : ℂ → ℂ) (G : ℂ → ℂ → ℂ), AnalyticOnNhd ℂ A U ∧ AnalyticOnNhd ℂ B U ∧
        AnalyticOnNhd ℂ (Function.uncurry G) (U ×ˢ W) ∧ MapsTo A U V ∧ MapsTo B U V ∧
        (∀ z ∈ U, ‖A z‖ ≤ r ∧ ‖B z‖ ≤ r ∧ ∀ y ∈ W, ‖G z y - 1‖ ≤ C * ε) ∧
        ∀ t : ℝ, A t = ↑(A t).re ∧ B t = ↑(B t).re ∧
          ‖A t + 1‖ ≤ K * ε ∧ ‖B t - 1‖ ≤ K * ε ∧
          lineProjection t '' radialBody f = Icc (A t).re (B t).re ∧
          chordSlice (radialBody f) t =ᵐ[volume]
            (Ioc (A t).re (B t).re).indicator (fun u : ℝ =>
              2 * (↑(Real.sqrt ((u - (A t).re) * ((B t).re - u))) : ℂ) * G t u) := by
  intro U
  obtain ⟨V,W,r,R,δ,K,C,e,hr,hR,hd,ho,hv,hw,hb,hin,hout,hK,hC,he,hchart⟩ :=
    radial_chart_data hη hs
  obtain ⟨d,hpos,hlaw⟩ := radial_contact_law hη hs
  have hR' : 0 < R - 1 := sub_pos.mpr (hr.trans hR)
  refine ⟨V,W,r,R,δ,K,C,min e (min d (min (1/K) (min 1 (R-1)))),
    hr,hR,hd,ho,hv,hw,hb,hin,hout,hK,hC,by positivity,?_⟩
  intro ε f hε hsmall hp hf herr hreal hc
  simp only [lt_min_iff] at hsmall
  obtain ⟨he₁,he₂,he₃,he₄,he₅⟩ := hsmall
  have hkε : K * ε < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hK).mp he₃
  have hs' : 0 < s := by linarith
  have ht (t : ℝ) : |(t : ℂ).im| < s := by simpa using hs'
  have hcf : Continuous (fun t : ℝ => (f t).re) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact Complex.continuous_re.continuousAt.comp
      ((hf t (ht t)).continuousAt.comp Complex.continuous_ofReal.continuousAt)
  have hl (t : ℝ) : 1-ε ≤ (f t).re := by
    have h := (Complex.abs_re_le_norm _).trans (herr t (ht t))
    rw [Complex.sub_re, Complex.one_re, abs_le] at h
    linarith
  have hbound (t : ℝ) : ‖f t‖ ≤ R := by
    have h := (norm_sub_norm_le (f t) 1).trans (herr t (ht t))
    rw [norm_one] at h
    linarith
  have hmem (x : ℝ) (hx : x ∈ Icc (-R) R) : (x : ℂ) ∈ W :=
    hout _ (hin x hx (mem_closedBall_self (by positivity))) (mem_closedBall_self hd.le)
  have hk := isCompact_radialBody hp hcf
  obtain ⟨A,B,hA,hB,hG,h⟩ := hchart hε he₁ hp hf herr
  let G := fun z => factor (physicalD η f z) (A z) (B z)
  refine ⟨hk,zero_mem_interior_radialBody (sub_pos.mpr he₄) hl,A,B,G,hA,hB,hG,fun z hz => (h z hz).1,fun z hz => (h z hz).2.1,?_,?_⟩
  · intro z hz
    obtain ⟨_,_,ea,eb,_,_,_,hco⟩ := h z hz
    exact ⟨ea,eb,fun y hy => hco.close y (subset_closure hy)⟩
  intro t
  have ht' : |(t : ℂ).im| < σ := by simpa using hσ
  obtain ⟨_,_,_,_,_,ea,eb,hco⟩ := h t ht'
  have h₀ := sub_pos.mpr he₄
  obtain ⟨ha,hb',hproj,hslice⟩ := physical_contacts hs' hp hf hreal hbound hk hc
    (zero_mem_interior_radialBody h₀ hl) (polarPoint_mem_radialBody f)
    (fun _ hz => exists_polarPoint_of_mem_frontier hp hcf h₀ hl hc hz)
    (hlaw hε he₂ hp hf herr t ht') hmem (ea.trans_lt hkε) (eb.trans_lt hkε) hco
  exact ⟨ha,hb',ea,eb,hproj,hslice⟩

#print axioms radial_physical_chart
end Wigner.Strip.Chord
