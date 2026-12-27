module
public import ChordRadial

@[expose] public section

/-!
# Fixed convex neighborhoods for the moving chord endpoints

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's strip.tex at 4a7e60ef, lines 117-125. Both Cauchy radii are
independent of the direction and the perturbation.
-/
open Set Metric
noncomputable section
namespace Wigner.Strip.Chord

private lemma fixed_collars {W : Set ℂ} (ho : IsOpen W)
    (hi : Complex.ofReal '' Icc (-1) 1 ⊆ W) :
    ∃ (T V : Set ℂ) (δ : ℝ), 0 < δ ∧ IsOpen T ∧ Convex ℝ T ∧
      IsOpen V ∧ Convex ℝ V ∧ Complex.ofReal '' Icc (-1) 1 ⊆ T ∧
      (∀ x ∈ T, closedBall x δ ⊆ V) ∧ (∀ z ∈ V, closedBall z δ ⊆ W) ∧
      (∀ a : ℂ, ‖a + 1‖ < δ → a ∈ T) ∧ (∀ b : ℂ, ‖b - 1‖ < δ → b ∈ T) := by
  let S := Complex.ofReal '' Icc (-1) 1
  have hc : Convex ℝ S := (convex_Icc (-1 : ℝ) 1).linear_image Complex.ofRealCLM.toLinearMap
  have hk : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  obtain ⟨d,hd,hw⟩ := hk.exists_cthickening_subset_open ho hi
  let δ := d / 5
  have hp : 0 < δ := by positivity
  refine ⟨thickening δ S,thickening (3 * δ) S,δ,hp,isOpen_thickening,hc.thickening _,
    isOpen_thickening,hc.thickening _,self_subset_thickening hp S,?_,?_,?_,?_⟩
  · intro x hx
    exact (closedBall_subset_cthickening hx δ).trans
      ((cthickening_thickening_subset hp.le δ S).trans
        (cthickening_subset_thickening' (by positivity) (by linarith) S))
  · intro z hz
    exact (closedBall_subset_cthickening hz δ).trans
      ((cthickening_thickening_subset hp.le (3 * δ) S).trans
        ((cthickening_mono (by unfold δ; linarith) S).trans hw))
  · intro a ha
    exact mem_thickening_iff.mpr ⟨-1, ⟨-1,by norm_num,by simp⟩,
      by simpa [dist_eq_norm] using ha⟩
  · intro b hb
    exact mem_thickening_iff.mpr ⟨1, ⟨1,by norm_num,by simp⟩,
      by simpa [dist_eq_norm] using hb⟩

/-- The moving zeros stay inside the innermost neighborhood. The analytic
factor on the outermost one is available for two successive estimates. -/
theorem radial_chord_collars {σ η s : ℝ} (hη : 0 < η) (hs : σ + η < s) :
    let U := {t : ℂ | |t.im| < σ}
    let D := fun f t => chordD (Real.exp (-η)) (Real.exp η) (polarX f t) (polarY f t)
    ∃ (T V W : Set ℂ) (δ K C ε₀ : ℝ), 0 < δ ∧ IsOpen T ∧ Convex ℝ T ∧
      IsOpen V ∧ Convex ℝ V ∧ IsOpen W ∧ Bornology.IsBounded W ∧
      (∀ x ∈ T, closedBall x δ ⊆ V) ∧ (∀ z ∈ V, closedBall z δ ⊆ W) ∧
      Complex.ofReal '' Icc (-1) 1 ⊆ T ∧ 0 < K ∧ 0 < C ∧ 0 < ε₀ ∧
      ∀ {ε : ℝ} {f : ℂ → ℂ}, 0 ≤ ε → ε < ε₀ →
      Function.Periodic f (2 * Real.pi) →
      AnalyticOnNhd ℂ f {z : ℂ | |z.im| < s} →
      (∀ z : ℂ, |z.im| < s → ‖f z - 1‖ ≤ ε) →
      ∃ a b : ℂ → ℂ, AnalyticOnNhd ℂ a U ∧ AnalyticOnNhd ℂ b U ∧
        AnalyticOnNhd ℂ (fun p : ℂ × ℂ =>
          factor (D f p.1) (a p.1) (b p.1) p.2) (U ×ˢ W) ∧
        ∀ t ∈ U, a t ∈ T ∧ b t ∈ T ∧ a t ≠ b t ∧
          ‖a t + 1‖ ≤ K * ε ∧ ‖b t - 1‖ ≤ K * ε ∧
          Continuation (D f t) (a t) (b t) W (C * ε) := by
  intro U D
  obtain ⟨W,K,C,e,ho,hb,hi,hK,hC,he,hfam⟩ := radial_chord_family hη hs
  obtain ⟨T,V,δ,hd,ht,hct,hv,hcv,hseg,hTV,hVW,hl,hr⟩ := fixed_collars ho hi
  refine ⟨T,V,W,δ,K,C,min e (δ/K),hd,ht,hct,hv,hcv,ho,hb,hTV,hVW,hseg,
    hK,hC,by positivity,?_⟩
  intro ε f hε hsmall hp hf herr
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hsmall
  have hKε : K * ε < δ := by rw [mul_comm]; exact (lt_div_iff₀ hK).mp h₂
  obtain ⟨a,b,ha,hb',hg,h⟩ := hfam hε h₁ hp hf herr
  refine ⟨a,b,ha,hb',hg,?_⟩
  intro t ht'
  obtain ⟨_,_,hab,ea,eb,cont⟩ := h t ht'
  exact ⟨hl _ (ea.trans_lt hKε),hr _ (eb.trans_lt hKε),hab,ea,eb,cont⟩

#print axioms radial_chord_collars
end Wigner.Strip.Chord
