module
public import FixedCountDyadicWeight

@[expose] public section

/-! The residual integral estimate for a normalized family. The constant
is chosen before the number of coordinates, the oscillator rows, the two
truncations and the decomposition into small, large and omitted axes. -/

noncomputable section
namespace Flandrin.FixedCount.Difference
open MeasureTheory Real _root_.Flandrin.FixedCount.Difference.Dyadic Wigner.FixedCount

theorem dyadic_band :
    ∃ K : ℝ, 0 < K ∧ ∀ (ρ : Type*) [Fintype ρ] (m : ℕ)
      (T : Fin (m+1) → Fin (m+1) → Fin (m+1) → ℝ)
      (E : ρ → ℝ) (a : ρ → Vec (m+1)) (ε U θ : Vec (m+1))
      (A Z : Finset (Fin (m+1))),
      Normal T E a U → (∀ i, 0 < ε i) → (∀ i, ε i < U i) → Disjoint A Z →
      ‖∫ y in band ε U A Z, residual (multiplier T E a) A Z θ y‖ ≤
        exp (K * ((m:ℝ)+1) * log (2*((m:ℝ)+1))) := by
  obtain ⟨K,hK,hcost⟩ := fixed_dyadic_uniform decayC decayc decayc_pos
  refine ⟨8+K,by positivity,?_⟩
  intro ρ _ m T E a ε U θ A Z H hε _ _
  let S := (codes_finite ε U A Z hε).toFinset
  have hm : 1 ≤ m+1 := Nat.succ_pos m
  have hsum := sum_classes S (boxNorm T E a ε U θ A Z) (weight (m+1))
    (weight_nonneg _) (common_nonneg (m+1))
    (fun _ hc => rectangle_bound H hε θ ((Set.Finite.mem_toFinset _).mp hc))
  have hw := hcost (m+1) hm (boxWeight (m+1)) (weight (m+1))
    (fun N => boxWeight_bound _ N hm) (weight_nonneg _)
    (fun _ _ => min_le_left _ _) (fun _ _ => min_le_right _ _)
    (S.sup high + 1) (S.sup depth + 1)
  rw [band_integral ε U A Z hε (multiplier_continuous T E a) θ]
  apply (norm_sum_le _ _).trans
  apply hsum.trans
  apply (mul_le_mul_of_nonneg_left hw (common_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_right (common_exp hm) (exp_pos _).le).trans_eq
  rw [← exp_add]
  congr 1
  push_cast
  ring

#print axioms dyadic_band
end Flandrin.FixedCount.Difference

