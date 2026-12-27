module
public import ChordRoots
public import ChordJoint

@[expose] public section

/-!
# Uniform continuation for a holomorphic family of chords

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team, following the planar
chapter team's argument in `research/manuscript/planar/strip.tex`
(`bp:continuation`) at 917b7d15a144a88635255775a3778744661b182d.
The choice of endpoint labels uses only the slice estimates, with
a single threshold for all complex directions.
-/

open Set
noncomputable section
namespace Wigner.Strip.Chord

/-- Uniform power-sum estimates and joint analyticity give holomorphic
endpoints and a jointly holomorphic factor with uniform slice bounds.
The constants depend only on the fixed neighborhood of the chord. -/
theorem uniform_chord_family {V : Set ℂ} (hV : IsOpen V) (hbd : Bornology.IsBounded V)
    (hl : (-1 : ℂ) ∈ V) (hu : (1 : ℂ) ∈ V) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
      ∀ {U : Set ℂ}, IsOpen U → ∀ {ε : ℝ}, ε < ε₀ → ∀ {s₁ s₂ : ℂ → ℂ → ℂ},
        AnalyticOnNhd ℂ (Function.uncurry s₁) (U ×ˢ V) →
        AnalyticOnNhd ℂ (Function.uncurry s₂) (U ×ˢ V) →
        (∀ t ∈ U, DifferentiableOn ℂ (s₁ t) (closure V)) →
        (∀ t ∈ U, DifferentiableOn ℂ (s₂ t) (closure V)) →
        (∀ t ∈ U, ∀ w ∈ frontier V, ‖s₁ t w‖ ≤ ε ∧ ‖s₂ t w - 2 * (1 - w ^ 2)‖ ≤ ε) →
        ∃ a b : ℂ → ℂ, AnalyticOnNhd ℂ a U ∧ AnalyticOnNhd ℂ b U ∧
          AnalyticOnNhd ℂ (fun p : ℂ × ℂ =>
            factor (discr (s₁ p.1) (s₂ p.1)) (a p.1) (b p.1) p.2) (U ×ˢ V) ∧
          ∀ t ∈ U, a t ∈ V ∧ b t ∈ V ∧ a t ≠ b t ∧ ‖a t + 1‖ ≤ ε ∧ ‖b t - 1‖ ≤ ε ∧
            discr (s₁ t) (s₂ t) (a t) = 0 ∧ discr (s₁ t) (s₂ t) (b t) = 0 ∧
            Continuation (discr (s₁ t) (s₂ t)) (a t) (b t) V (C * ε) := by
  obtain ⟨C, ε₀, hC, hε₀, h⟩ := uniform_complex_chords hV hbd hl hu
  refine ⟨C, min ε₀ 1, hC, by positivity, ?_⟩
  intro U hU ε hε s₁ s₂ h₁ h₂ hd₁ hd₂ hp
  obtain ⟨hsmall, hunit⟩ := lt_min_iff.mp hε
  choose! a b ha hb hab hla hub hDa hDb hc using fun t ht =>
    h hsmall (hd₁ t ht) (hd₂ t ht) (hp t ht)
  let D (t : ℂ) := discr (s₁ t) (s₂ t)
  have hD : AnalyticOnNhd ℂ (Function.uncurry D) (U ×ˢ V) :=
    (((analyticOnNhd_const (v := (2 : ℂ))).mul h₂).fun_sub (h₁.fun_pow 2)).div_const
  obtain ⟨hA, hB⟩ := analytic_endpoints hU hV hD
    (fun t ht => ⟨ha t ht, (hla t ht).trans_lt hunit⟩)
    (fun t ht => ⟨hb t ht, (hub t ht).trans_lt hunit⟩) hc
  have hf := analytic_factor (D := D) (a := a) (b := b) (η := C * ε) hU hV hD hA hB hc
  exact ⟨a, b, hA, hB, hf, fun t ht =>
    ⟨ha t ht, hb t ht, hab t ht, hla t ht, hub t ht, hDa t ht, hDb t ht, hc t ht⟩⟩

#print axioms uniform_chord_family

end Wigner.Strip.Chord
