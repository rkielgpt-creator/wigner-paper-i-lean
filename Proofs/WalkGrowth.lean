module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Logarithmic growth of the exponential average

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's proof in `walk.tex` (5460dd1c, lines 119-121). Here the argument
of the exponential average is real. The limits for the discrete truncated
statistics in `WalkEdge` concern a different function.
-/

noncomputable section
namespace Wigner.Walk
open Filter Real Topology

variable {F : ℝ → ℝ} {S : Set ℝ}
  (hone : ∀ b, (∀ s ∈ S, s ≤ b) → 1 ≤ b)
  (hup : ∀ b, (∀ s ∈ S, s ≤ b) → ∀ x : ℝ, 0 ≤ x → F x ≤ exp (x*b))
  (hlo : ∀ r : ℝ, 0 < r → (∃ s ∈ S, r < s) →
    ∃ a : ℝ, 0 < a ∧ ∀ x : ℝ, 0 ≤ x → a * exp (x*r) ≤ F x)

include hlo in
/-- For a slightly higher rate `r`, the additive correction `log a / x`
tends to zero. This gives the lower estimate even for negative `b`. -/
private theorem eventually_log_growth_gt {b : ℝ} (hb : ∃ s ∈ S, max 0 b < s) :
    ∀ᶠ x : ℝ in atTop, 0 < F x ∧ b < log (F x) / x := by
  obtain ⟨s, hs, hbs⟩ := hb
  obtain ⟨r, hr, hrs⟩ := exists_between hbs
  obtain ⟨hr₀, hbr⟩ := max_lt_iff.mp hr
  obtain ⟨a, ha, hbound⟩ := hlo r hr₀ ⟨s, hs, hrs⟩
  have hlim : Tendsto (fun x : ℝ => log a / x + r) atTop (𝓝 r) := by
    simpa only [zero_add, id_eq] using
      ((tendsto_const_nhds (x := log a)).div_atTop (tendsto_id (α := ℝ))).add_const r
  filter_upwards [(tendsto_order.mp hlim).1 b hbr, eventually_gt_atTop 0] with x hbx hx
  have hpos := mul_pos ha (exp_pos (x*r))
  refine ⟨hpos.trans_le (hbound x hx.le), hbx.trans_le ?_⟩
  have hl := div_le_div_of_nonneg_right (log_le_log hpos (hbound x hx.le)) hx.le
  rwa [log_mul ha.ne' (exp_pos _).ne', log_exp, add_div, mul_div_cancel_left₀ _ hx.ne'] at hl

include hone hup hlo in
/-- The logarithmic growth rate is the least upper bound of the spectral values. -/
theorem log_growth {M : ℝ} (hM : IsLUB S M) :
    Tendsto (fun x : ℝ => log (F x) / x) atTop (𝓝 M) := by
  have hupper := mem_upperBounds.mp hM.1
  have hpos := zero_lt_one.trans_le (hone M hupper)
  have hl (b : ℝ) (hb : b < M) : ∀ᶠ x : ℝ in atTop, 0 < F x ∧ b < log (F x) / x := by
    obtain ⟨s, hs, hbs, _⟩ := hM.exists_between (max_lt hpos hb)
    exact eventually_log_growth_gt hlo ⟨s, hs, hbs⟩
  refine tendsto_order.mpr ⟨fun b hb => (hl b hb).mono fun _ hx => hx.2, ?_⟩
  intro b hb
  filter_upwards [hl 0 hpos, eventually_gt_atTop 0] with x hF hx
  refine lt_of_le_of_lt ?_ hb
  rw [div_le_iff₀ hx, mul_comm]
  exact (log_le_iff_le_exp hF.1).mpr (hup M hupper x hx.le)

include hone hup hlo in
/-- A finite upper bound suffices. The hypothesis on upper bounds rules out an empty set. -/
theorem log_growth_sSup (hS : BddAbove S) :
    Tendsto (fun x : ℝ => log (F x) / x) atTop (𝓝 (sSup S)) := by
  have hne : S.Nonempty := by
    by_contra h
    exact zero_lt_one.not_ge (hone 0 fun s hs => (h ⟨s, hs⟩).elim)
  exact log_growth hone hup hlo (isLUB_csSup hne hS)

include hlo in
/-- With unbounded spectral values, the lower estimates alone force divergence. -/
theorem log_growth_unbounded (hS : ¬BddAbove S) :
    Tendsto (fun x : ℝ => log (F x) / x) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  exact (eventually_log_growth_gt hlo (not_bddAbove_iff.mp hS (max 0 b))).mono
    fun _ hx => hx.2.le

#print axioms log_growth
#print axioms log_growth_sSup
#print axioms log_growth_unbounded
end Wigner.Walk
