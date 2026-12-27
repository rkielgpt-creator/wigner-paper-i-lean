module
public import OpposingCenterDecay
public import OpposingGramDecay

@[expose] public section

/-!
Paper I supplement, center of Proposition 6.1. Uniform bounds on the
actual weighted rank-one integrals, with arbitrary linear phases and a
bounded time coefficient. The low-frequency estimate sums the entire
range in one step, and the high-frequency estimate gains σ q².
-/
noncomputable section
namespace Flandrin.OpposingCenter
open MeasureTheory Real Set
open Flandrin.OpposingGram

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

variable {b σ q B : ℝ}
  {F H : ℝ → Lp ℂ 2 (volume : Measure V)} {c : ℝ → ℂ}

theorem sorted {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f : ℝ → E} {S : Set ℝ} {C r : ℝ} (hC : 0 ≤ C)
    (hz : ∀ x ∉ S, f x = 0)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → ‖inner ℂ (f x) (f y)‖ ≤ C/(1+|x-y| / r)^2) :
    ∀ x y, ‖inner ℂ (f x) (f y)‖ ≤ C/(1+|x-y| / r)^2 := by
  intro x y
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · rcases le_total x y with he | he
      · exact h x hx y hy he
      · rw [norm_inner_symm,abs_sub_comm]
        exact h y hy x hx he
    · rw [hz y hy,inner_zero_right,norm_zero]
      exact div_nonneg hC (sq_nonneg _)
  · rw [hz x hx,inner_zero_left,norm_zero]
    exact div_nonneg hC (sq_nonneg _)

theorem center_low (hd : Module.finrank ℝ V = 4) (hb : 1 ≤ b) (hσ : 0 < σ)
    {S : Set ℝ} (hs : S ⊆ Ioc 0 1) {w z : ℝ → V}
    (hF : MemLp F 2) (hH : MemLp H 2) (hf : ∀ x ∉ S, F x = 0) (hh : ∀ x ∉ S, H x = 0)
    (ho : ∀ x ∈ S, F x = fixedVector hd σ (-alpha b x) (w x) hσ)
    (hi : ∀ x, ∀ hx : x ∈ S, H x = smallVector hd σ x (beta b x) (z x) hσ (hs hx).1)
    (hc : AEStronglyMeasurable c) (hB : 0 ≤ B) (hcoeff : ∀ x, ‖c x‖ ≤ B)
    (u : Lp ℂ 2 (volume : Measure V)) :
    ‖∫ x, (c x * inner ℂ (H x) u) • F x‖ ≤
      B * gramCost b * π * σ * ‖u‖ := by
  have hG := gramCost_nonneg b
  rw [← Real.sqrt_sq hG, sq]
  refine center_rank_one hF hH hG hG hB hσ (sorted hG hf ?_) (sorted hG hh ?_)
    hc hcoeff u
  · intro x hx y hy hxy
    rw [ho x hx,ho y hy]
    have h₂ := (hs hy).2.trans (by norm_num : (1:ℝ) ≤ 2*1)
    simpa only [one_pow,mul_one] using
      output_decay hd hb hσ le_rfl (hs hx).1 hxy h₂ (w x) (w y)
  · intro x hx y hy hxy
    rw [hi x hx,hi y hy]
    exact small_decay hd hb hσ (hs hx).1 hxy (z x) (z y)

theorem center_high (hd : Module.finrank ℝ V = 4) (hb : 1 ≤ b) (hσ : 0 < σ) (hq : 1 ≤ q)
    {S : Set ℝ} (hs : S ⊆ Icc q (2*q)) {w z : ℝ → V}
    (hF : MemLp F 2) (hH : MemLp H 2) (hf : ∀ x ∉ S, F x = 0) (hh : ∀ x ∉ S, H x = 0)
    (ho : ∀ x ∈ S, F x = fixedVector hd σ (-alpha b x) (w x) hσ)
    (hi : ∀ x ∈ S, H x = fixedVector hd σ (beta b x) (z x) hσ)
    (hc : AEStronglyMeasurable c) (hB : 0 ≤ B) (hcoeff : ∀ x, ‖c x‖ ≤ B)
    (u : Lp ℂ 2 (volume : Measure V)) :
    ‖∫ x, (c x * inner ℂ (H x) u) • F x‖ ≤
      B * gramCost b * π * (σ*q^2) * ‖u‖ := by
  have hG := gramCost_nonneg b
  rw [← Real.sqrt_sq hG, sq]
  refine center_rank_one hF hH hG hG hB (by positivity) (sorted hG hf ?_) (sorted hG hh ?_)
    hc hcoeff u
  · intro x hx y hy hxy
    rw [ho x hx,ho y hy]
    exact output_decay hd hb hσ hq ((lt_of_lt_of_le zero_lt_one hq).trans_le (hs hx).1)
      hxy (hs hy).2 (w x) (w y)
  · intro x hx y hy hxy
    rw [hi x hx,hi y hy]
    exact input_large_decay hd hb hσ hq ((lt_of_lt_of_le zero_lt_one hq).trans_le (hs hx).1)
      hxy (hs hy).2 (z x) (z y)

#print axioms center_low
#print axioms center_high
end Flandrin.OpposingCenter
