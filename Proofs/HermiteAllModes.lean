module
public import HermiteTailTransfer
public import LowAction

@[expose] public section

/-!
# The physical Hermite tail lemma with a common constant

All statements use the same exterior integral and variational cost.
-/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Set

theorem cost_bounds {V a : ℝ} (hv : 0 ≤ V) (ha : 0 ≤ a) :
    0 ≤ cost V a ∧ cost V a ≤ V := by
  let S := (fun t : ℝ => V * tanh t - 2*a*t) '' Ici 0
  have hu : V ∈ upperBounds S := by
    rintro y ⟨t,ht,rfl⟩
    have ht' : 0 ≤ t := ht
    exact (sub_le_self _ (by positivity)).trans
      (mul_le_of_le_one_right hv (tanh_lt_one t).le)
  have hz : 0 ∈ S := ⟨0, mem_Ici.mpr le_rfl, by simp⟩
  exact ⟨le_csSup ⟨V,hu⟩ hz, csSup_le ⟨0,hz⟩ hu⟩

theorem hermite_tail_low {R S : ℝ} (hr : 0 ≤ R) (hrs : R < S) :
    ∃ c : ℝ, 0 < c ∧ ∀ (h : ℝ) (n : ℕ), 0 < h → h ≤ 1 →
      c * h * exp (-cost (S^2) ((n:ℝ)*h)/h) ≤ hermiteTail h n R :=
  hermite_tail_low_of_pointwise Low.pointwise hr hrs

theorem hermite_tail {R S : ℝ} (hr : 0 ≤ R) (hrs : R < S) :
    ∃ c : ℝ, 0 < c ∧ ∀ (h : ℝ) (n : ℕ), 0 < h →
      (h ≤ 1 → c * h * exp (-cost (S^2) ((n:ℝ)*h)/h) ≤ hermiteTail h n R) ∧
      (S^2/2 ≤ (n:ℝ)*h ∨ 1 ≤ h → c ≤ hermiteTail h n R) := by
  obtain ⟨a,ha,hl⟩ := hermite_tail_low hr hrs
  obtain ⟨b,hb,hu⟩ := hermite_tail_high hr hrs
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro h n hh
  exact ⟨fun h₁ => (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_left a b) hh.le) (exp_pos _).le).trans (hl h n hh h₁),
    fun h₂ => (min_le_right a b).trans (hu h n hh h₂)⟩

theorem hermite_tail_global {R S : ℝ} (hr : 0 ≤ R) (hrs : R < S) :
    ∃ c : ℝ, 0 < c ∧ ∀ (h : ℝ) (n : ℕ), 0 < h →
      c * min h 1 * exp (-S^2/h) ≤
        c * min h 1 * exp (-cost (S^2) ((n:ℝ)*h)/h) ∧
      c * min h 1 * exp (-cost (S^2) ((n:ℝ)*h)/h) ≤ hermiteTail h n R := by
  obtain ⟨c,hc,ht⟩ := hermite_tail hr hrs
  refine ⟨c,hc,?_⟩
  intro h n hh
  obtain ⟨hp,hv⟩ := cost_bounds (sq_nonneg S) (show 0 ≤ (n:ℝ)*h by positivity)
  constructor
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg hv) hh.le)) (by positivity)
  · rcases le_total h 1 with h₁|h₁
    · rw [min_eq_left h₁]
      exact (ht h n hh).1 h₁
    · rw [min_eq_right h₁, mul_one]
      exact (mul_le_of_le_one_right hc.le (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) hh.le))).trans
        ((ht h n hh).2 (Or.inr h₁))

#print axioms cost_bounds
#print axioms hermite_tail_low
#print axioms hermite_tail
#print axioms hermite_tail_global
end Wigner.Fock
