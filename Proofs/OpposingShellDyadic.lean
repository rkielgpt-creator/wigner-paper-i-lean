module
public import OpposingShellOverlap

@[expose] public section

noncomputable section
namespace Flandrin.OpposingShell
open Real Finset
open scoped ComplexConjugate InnerProductSpace
variable {ι κ τ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory ContinuousLinearMap
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

variable {m : ℤ → Symbol X} {b : ℝ} {w : ℕ} {r : X → ℝ}

/-- Geometric shells for any real observable r. The spacing b is
2 for radius and 4 for a squared dyadic scale. -/
def Shells (m : ℤ → Symbol X) (r : X → ℝ) (a b : ℝ) (w : ℕ) :=
  ∀ i x, (m i).value x ≠ 0 → a*b^i ≤ r x ∧ r x ≤ a*b^i*b^w

theorem Shells.count {a : ℝ} (h : Shells m r a b w) (ha : 0 < a) (hb : 1 < b)
    (x : X) (s : Finset ℤ) (hs : ∀ i ∈ s, (m i).value x ≠ 0) :
    s.card ≤ w+1 := by
  rcases s.eq_empty_or_nonempty with he|he
  · simp [he]
  let k := s.min' he
  have hk : k ∈ s := s.min'_mem he
  have h₀ : 0 < b := zero_lt_one.trans hb
  have hu := (h k x (hs k hk)).2
  have hi : s ⊆ Icc k (k+w) := by
    intro i hi
    refine mem_Icc.mpr ⟨s.min'_le i hi,?_⟩
    by_contra! hn
    have he := mul_lt_mul_of_pos_left (zpow_lt_zpow_right₀ hb hn) ha
    rw [zpow_add₀ h₀.ne',zpow_natCast,← mul_assoc] at he
    exact (not_lt_of_ge ((h i x (hs i hi)).1.trans hu)) he
  refine (card_le_card hi).trans ?_
  rw [Int.card_Icc]
  omega

def overlapFactor (w : ℕ) : ℝ := √((w:ℝ)+1)

theorem Shells.overlap {a : ℝ} (h : Shells m r a b w) (ha : 0 < a) (hb : 1 < b) :
    Overlap m (overlapFactor w) := by
  classical
  refine ⟨sqrt_nonneg _,?_⟩
  intro s x
  let t := s.filter (fun i => (m i).value x ≠ 0)
  have ht := h.count ha hb x t (fun _ hi => (mem_filter.mp hi).2)
  have he : ∑ i ∈ t, ‖(m i).value x‖^2 = ∑ i ∈ s, ‖(m i).value x‖^2 := by
    apply sum_filter_of_ne
    intro i _ hi hz
    simp [hz] at hi
  rw [← he,overlapFactor,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _ ∈ t, (1:ℝ) := sum_le_sum fun i _ => by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) ((m i).bound x) 2
    _ = (t.card:ℝ) := by simp
    _ ≤ (w:ℝ)+1 := by exact_mod_cast ht

end Flandrin.OpposingShell
