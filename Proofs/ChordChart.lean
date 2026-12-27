module
public import ChordCollars

@[expose] public section

/-!
# A common enlarged interval for the angular charts

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team. Implements the radius
choice in the bounded planar team's strip.tex, lines 128-131, at 4a7e60ef,
with the quantitative margins requested by Account 5 at 9639330f.
-/
open Set Metric
noncomputable section
namespace Wigner.Strip.Chord

private lemma clamp_segment {x d : ℝ} (hd : 0 < d)
    (hx : x ∈ Icc (-(1+d)) (1+d)) :
    ∃ y ∈ Icc (-1 : ℝ) 1, dist (x : ℂ) (y : ℂ) ≤ d := by
  have h (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) (he : |x-y| ≤ d) :
      ∃ z ∈ Icc (-1 : ℝ) 1, dist (x : ℂ) (z : ℂ) ≤ d := by
    refine ⟨y,hy,?_⟩
    rwa [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨hl,hu⟩ := hx
  by_cases ha : x < -1
  · exact h (-1) (by norm_num) (abs_le.mpr ⟨by linarith, by linarith⟩)
  by_cases hb : 1 < x
  · exact h 1 (by norm_num) (abs_le.mpr ⟨by linarith, by linarith⟩)
  exact h x ⟨le_of_not_gt ha,le_of_not_gt hb⟩ (by simpa using hd.le)

/-- Open convex inner chart and two closed margins for RampChart.
The endpoint bounds are complex norm bounds. Reality and the actual
projection and fiber identities are separate geometric steps. -/
theorem radial_chart_data {σ η s : ℝ} (hη : 0 < η) (hs : σ + η < s) :
    let U := {t : ℂ | |t.im| < σ}
    let D := fun f t => chordD (Real.exp (-η)) (Real.exp η) (polarX f t) (polarY f t)
    ∃ (V W : Set ℂ) (r R δ K C ε₀ : ℝ), 1 < r ∧ r < R ∧ 0 < δ ∧
      IsOpen V ∧ Convex ℝ V ∧ IsOpen W ∧ Bornology.IsBounded W ∧
      (∀ x ∈ Icc (-R) R, closedBall (x : ℂ) (3 * δ) ⊆ V) ∧
      (∀ z ∈ V, closedBall z δ ⊆ W) ∧ 0 < K ∧ 0 < C ∧ 0 < ε₀ ∧
      ∀ {ε : ℝ} {f : ℂ → ℂ}, 0 ≤ ε → ε < ε₀ →
      Function.Periodic f (2 * Real.pi) →
      AnalyticOnNhd ℂ f {z : ℂ | |z.im| < s} →
      (∀ z : ℂ, |z.im| < s → ‖f z - 1‖ ≤ ε) →
      ∃ a b : ℂ → ℂ, AnalyticOnNhd ℂ a U ∧ AnalyticOnNhd ℂ b U ∧
        AnalyticOnNhd ℂ (fun p : ℂ × ℂ =>
          factor (D f p.1) (a p.1) (b p.1) p.2) (U ×ˢ W) ∧
        ∀ t ∈ U, a t ∈ V ∧ b t ∈ V ∧ ‖a t‖ ≤ r ∧ ‖b t‖ ≤ r ∧ a t ≠ b t ∧
          ‖a t + 1‖ ≤ K * ε ∧ ‖b t - 1‖ ≤ K * ε ∧
          Continuation (D f t) (a t) (b t) W (C * ε) := by
  intro U D
  obtain ⟨T,V,W,d,K,C,e,hd,_,_,hv,hcv,ho,hb,hTV,hVW,hseg,hK,hC,he,hfam⟩ :=
    radial_chord_collars hη hs
  have hsub : T ⊆ V := fun x hx => hTV x hx (mem_closedBall_self hd.le)
  refine ⟨V,W,1+d/4,1+d/2,d/8,K,C,min e (d/4/K),by linarith,by linarith,
    by positivity,hv,hcv,ho,hb,?_,?_,hK,hC,by positivity,?_⟩
  · intro x hx z hz
    obtain ⟨y,hy,hxy⟩ := clamp_segment (half_pos hd) hx
    apply hTV _ (hseg ⟨y,hy,rfl⟩)
    exact mem_closedBall.mpr ((dist_triangle z (x : ℂ) (y : ℂ)).trans
      ((add_le_add (mem_closedBall.mp hz) hxy).trans (by linarith)))
  · exact fun z hz => (closedBall_subset_closedBall (by linarith)).trans (hVW z hz)
  intro ε f hε hsmall hp hf herr
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hsmall
  have hKε : K * ε < d/4 := by rw [mul_comm]; exact (lt_div_iff₀ hK).mp h₂
  obtain ⟨a,b,ha,hb',hg,h⟩ := hfam hε h₁ hp hf herr
  refine ⟨a,b,ha,hb',hg,?_⟩
  intro t ht
  obtain ⟨hat,hbt,hab,ea,eb,cont⟩ := h t ht
  refine ⟨hsub hat,hsub hbt,?_,?_,hab,ea,eb,cont⟩
  · have H := norm_sub_norm_le (a t) (-1)
    rw [norm_neg, norm_one, sub_neg_eq_add] at H
    linarith
  · have H := norm_sub_norm_le (b t) 1
    rw [norm_one] at H
    linarith

#print axioms radial_chart_data
end Wigner.Strip.Chord
