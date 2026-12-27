module
public import ChordUniform
public import ChordFamily
public import ChordMomentJoint

@[expose] public section

/-!
# A joint analytic chord factor directly from the two boundary circles

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team. This assembles the
annular estimates and moving-zero argument of the bounded planar team's
strip.tex at 917b7d15. Identification with the real intersections remains separate.
-/
open Set Metric
noncomputable section
namespace Wigner.Strip.Chord

def chordD (r R : ℝ) (X Y : ℂ → ℂ) :=
  discr (annulusMoment r R X Y 1) (annulusMoment r R X Y 2)

set_option maxHeartbeats 1200000 in
theorem annular_chord_family {r R : ℝ} (hr : 0 < r) (hr' : r < 1) (hR : 1 < R) :
    ∃ (V : Set ℂ) (K C ε₀ : ℝ), IsOpen V ∧ Bornology.IsBounded V ∧
      Complex.ofReal '' Icc (-1) 1 ⊆ V ∧ 0 < K ∧ 0 < C ∧ 0 < ε₀ ∧
      ∀ {U : Set ℂ}, IsOpen U → ∀ {ε : ℝ}, ε < ε₀ →
      ∀ {X Y : ℂ → ℂ → ℂ},
        AnalyticOnNhd ℂ (Function.uncurry X) (U ×ˢ rims r R) →
        AnalyticOnNhd ℂ (Function.uncurry Y) (U ×ˢ rims r R) →
        (∀ t ∈ U, diskError r R ε (X t) (Y t)) →
        ∃ a b : ℂ → ℂ, AnalyticOnNhd ℂ a U ∧ AnalyticOnNhd ℂ b U ∧
          AnalyticOnNhd ℂ (fun p : ℂ × ℂ =>
            factor (chordD r R (X p.1) (Y p.1)) (a p.1) (b p.1) p.2) (U ×ˢ V) ∧
          ∀ t ∈ U, a t ∈ V ∧ b t ∈ V ∧ a t ≠ b t ∧
            ‖a t + 1‖ ≤ K * ε ∧ ‖b t - 1‖ ≤ K * ε ∧
            Continuation (chordD r R (X t) (Y t)) (a t) (b t) V (C * ε) := by
  obtain ⟨V,K,e,ho,hb,hs,hK,he,est⟩ := uniform_power_sums hr hr' hR
  have hl : (-1 : ℂ) ∈ V := hs ⟨-1, by norm_num, by simp⟩
  have hu : (1 : ℂ) ∈ V := hs ⟨1, by norm_num, by simp⟩
  obtain ⟨C,δ,hC,hδ,fam⟩ := uniform_chord_family ho hb hl hu
  refine ⟨V, K, C*K, min e (δ/K), ho,hb,hs,hK,by positivity,by positivity,?_⟩
  intro U hU ε hε X Y hX hY herr
  obtain ⟨hsmall,hbound⟩ := lt_min_iff.mp hε
  have hKε : K * ε < δ := by rw [mul_comm]; exact (lt_div_iff₀ hK).mp hbound
  have h (t : ℂ) (ht : t ∈ U) := est hsmall
    (X := X t) (Y := Y t) ((hX.curry_right (x := t)).mono fun _ hw => ⟨ht,hw⟩)
    ((hY.curry_right (x := t)).mono fun _ hw => ⟨ht,hw⟩) (herr t ht)
  have hj := annulusMoment_analyticOnNhd hr.le (zero_lt_one.trans hR).le hU ho hX hY
    (fun t ht x hx => (h t ht).1 x (subset_closure hx))
  obtain ⟨a,b,ha,hb',hf,hc⟩ := fam hU hKε
    (s₁ := fun t => annulusMoment r R (X t) (Y t) 1)
    (s₂ := fun t => annulusMoment r R (X t) (Y t) 2) (hj 1) (hj 2)
    (fun t ht => (h t ht).2.1 1) (fun t ht => (h t ht).2.1 2)
    (fun t ht x hx => (h t ht).2.2 x hx.1)
  refine ⟨a,b,ha,hb',hf,?_⟩
  intro t ht
  obtain ⟨aV,bV,hab,ea,eb,_,_,hc'⟩ := hc t ht
  rw [mul_assoc]
  exact ⟨aV,bV,hab,ea,eb,hc'⟩

#print axioms annular_chord_family
end Wigner.Strip.Chord
