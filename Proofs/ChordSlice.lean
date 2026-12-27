module
public import RadonFilter
public import ChordLength
public import PlaneChart

@[expose] public section

/-!
# The Radon slice from the two chord moments

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team, following the bounded
planar team's strip.tex at 5c22cd01, lines 112-120. Only interior fibers
enter the moment calculation. The two supporting lines are exceptional
on a set of Lebesgue measure zero.
-/

open Set MeasureTheory Filter Wigner.Fock
noncomputable section
namespace Wigner.Strip.Chord

/-- The analytic chord factor gives the physical slice almost everywhere. -/
theorem slice_from_moments {K : Set ℂ} {t a b ε : ℝ} {s₁ s₂ : ℂ → ℂ} {V : Set ℂ}
    (hk : MeasurableSet K) (hp : lineProjection t '' K = Icc a b)
    (hc : Continuation (discr s₁ s₂) a b V ε) (hs : ∀ x ∈ Icc a b, (x : ℂ) ∈ V)
    (hm : ∀ x ∈ Ioo a b, ∃ p q : ℝ, p < q ∧ {y | ray t x y ∈ K} = Icc p q ∧
      s₁ x = (p : ℂ) + q ∧ s₂ x = (p : ℂ) ^ 2 + (q : ℂ) ^ 2) :
    chordSlice K t =ᵐ[volume] (Ioc a b).indicator (fun u : ℝ =>
      2 * (↑(Real.sqrt ((u - a) * (b - u))) : ℂ) * factor (discr s₁ s₂) a b u) := by
  have ha : ∀ᵐ x : ℝ, x ≠ a := by simp [ae_iff, measure_singleton]
  have hb : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [ha, hb] with x hxa hxb
  rw [chordSlice_eq_length hk]
  by_cases hx : x ∈ Icc a b
  · have hxo : x ∈ Ioo a b := ⟨hx.1.lt_of_ne hxa.symm, hx.2.lt_of_ne hxb⟩
    obtain ⟨p, q, hpq, hf, h₁, h₂⟩ := hm x hxo
    obtain ⟨him, hlen⟩ := hc.real_chord hxo (hs x hx) h₁ h₂
    have hg : ((factor (discr s₁ s₂) a b x).re : ℂ) = factor (discr s₁ s₂) a b x :=
      Complex.ext rfl him.symm
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hpq)] at hlen
    rw [indicator_of_mem (Ioo_subset_Ioc_self hxo), hf, Real.volume_real_Icc,
      max_eq_left (sub_nonneg.mpr hpq.le), hlen, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_ofNat, hg]
  · have ho : x ∉ lineProjection t '' K := by rwa [hp]
    have he : {y | ray t x y ∈ K} = ∅ :=
      eq_empty_of_forall_notMem fun y hy => ho ⟨ray t x y, hy, lineProjection_ray t x y⟩
    rw [indicator_of_notMem (fun h => hx (Ioc_subset_Icc_self h)), he]
    simp

#print axioms slice_from_moments

end Wigner.Strip.Chord
