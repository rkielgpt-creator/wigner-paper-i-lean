module
public import FixedCountReassemble

@[expose] public section

/-! # The normalized scalar estimate from the dyadic band bound -/

noncomputable section
namespace Flandrin.FixedCount.Difference
open Set MeasureTheory Oscillator Real
open WignerPaperIFixedEuler.Augmented (rescaledCubic)

theorem partition_cost (m : ℕ) (K : ℝ) :
    128^(m+1) * exp (K * ((m:ℝ)+1) * log (2*((m:ℝ)+1))) ≤
    exp ((K+7) * ((m:ℝ)+1) * log (2*((m:ℝ)+1))) := by
  have hl : log 2 ≤ log (2*((m:ℝ)+1)) := Real.log_le_log (by norm_num)
    (by linarith only [Nat.cast_nonneg (α:=ℝ) m])
  have he : (128:ℝ)^(m+1) = exp (7*((m:ℝ)+1) * log 2) := by
    rw [show 7*((m:ℝ)+1)*log 2 = ((m+1:ℕ):ℝ)*((7:ℕ)*log 2) by push_cast;ring,
      Real.exp_natCast_mul,Real.exp_natCast_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
    norm_num
  rw [he,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 7*((m:ℝ)+1) by positivity)]

def BandBound (K : ℝ) : Prop :=
  ∀ (ρ : Type) [Fintype ρ] (m : ℕ)
    (T : Fin (m+1) → Fin (m+1) → Fin (m+1) → ℝ) (E : ρ → ℝ) (a : ρ → Vec (m+1))
    (ε U θ : Vec (m+1)) (A Z : Finset (Fin (m+1))),
    Normal T E a U → (∀ i, 0 < ε i) → (∀ i, ε i < U i) → Disjoint A Z →
    ‖∫ y in band ε U A Z, residual (multiplier T E a) A Z θ y‖ ≤
      exp (K * ((m:ℝ)+1) * log (2*((m:ℝ)+1)))

theorem normal_of_band {K : ℝ} (hg : BandBound K)
    (ρ : Type) [Fintype ρ] (m : ℕ)
    (T : Fin (m+1) → Fin (m+1) → Fin (m+1) → ℝ) (E : ρ → ℝ) (a : ρ → Vec (m+1))
    (ε U θ : Vec (m+1)) (H : Normal T E a U) (hε : ∀ i, 0 < ε i) (hu : ∀ i, ε i < U i) :
    ‖∫ y in cut ε U, scalar (rescaledCubic T) a E θ y‖ ≤
      exp ((K+7) * ((m:ℝ)+1) * log (2*((m:ℝ)+1))) := by
  simp_rw [scalar_multiplier]
  exact (cut_cost hε U (multiplier_continuous T E a) θ (Real.exp_pos _).le
    (fun η A Z hd => hg ρ m T E a ε U η A Z H hε hu hd)).trans (partition_cost m K)

#print axioms normal_of_band
end Flandrin.FixedCount.Difference
