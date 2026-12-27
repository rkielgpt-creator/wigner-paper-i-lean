module
public import FixedCountOmit

@[expose] public section

/-! # Reconstruction from the active-coordinate integrals -/

noncomputable section
namespace Flandrin.FixedCount.Difference
open Set MeasureTheory Oscillator

variable {m : ℕ} {ε U θ : Vec (m+1)} {f : Vec (m+1) → ℂ}

theorem expanded_band (hε : ∀ i, 0 < ε i) (U : Vec (m+1)) (hf : Continuous f)
    (θ : Vec (m+1)) (S : Finset (Fin (m+1))) :
    (∫ y in band ε U S ∅, linearKernel θ y * f y) =
      ∑ A ∈ S.powerset, ∫ y in band ε U S ∅, residual f A (S \ A) θ y := by
  rw [← integral_finsetSum _ (fun A _ => residual_band_integrable hε U hf S ∅ A (S \ A) θ)]
  congr 1
  funext y
  simp only [residual,processed,←Finset.mul_sum,expansion]

theorem expanded_cost (hε : ∀ i, 0 < ε i) (U : Vec (m+1)) (hf : Continuous f)
    (θ : Vec (m+1)) (S : Finset (Fin (m+1))) {B : ℝ} (hb : 0 ≤ B)
    (hg : ∀ (η : Vec (m+1)) (A Z : Finset (Fin (m+1))), Disjoint A Z →
      ‖∫ y in band ε U A Z, residual f A Z η y‖ ≤ B) :
    ‖∫ y in band ε U S ∅, linearKernel θ y * f y‖ ≤
      2^(m+1) * (32^(m+1) * B) := by
  rw [expanded_band hε U hf θ S]
  apply (norm_sum_le_of_le _ (n := fun _ => 32^(m+1)*B)
    (fun _ ha => omit_all hε U hf θ (Finset.mem_powerset.mp ha) hb hg)).trans
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  have hc : S.card ≤ m+1 := by simpa using Finset.card_le_univ S
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hc) (by positivity)

theorem cut_cost (hε : ∀ i, 0 < ε i) (U : Vec (m+1)) (hf : Continuous f)
    (θ : Vec (m+1)) {B : ℝ} (hb : 0 ≤ B)
    (hg : ∀ (η : Vec (m+1)) (A Z : Finset (Fin (m+1))), Disjoint A Z →
      ‖∫ y in band ε U A Z, residual f A Z η y‖ ≤ B) :
    ‖∫ y in cut ε U, linearKernel θ y * f y‖ ≤ 128^(m+1) * B := by
  have hi (S : Finset (Fin (m+1))) :
      IntegrableOn (fun y => linearKernel θ y * f y) (band ε U S ∅) := by
    have he : residual f ∅ ∅ θ = fun y => linearKernel θ y * f y := by
      funext y
      rw [residual,processed,delta_empty,mask_empty]
    rw [←he]
    exact residual_band_integrable hε U hf S ∅ ∅ ∅ θ
  rw [integral_cut_partition ε U _ hi]
  apply (norm_sum_le_of_le _ (n := fun _ => 2^(m+1)*(32^(m+1)*B))
    (fun S _ => expanded_cost hε U hf θ S hb hg)).trans_eq
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_finset,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat,←mul_assoc,←mul_assoc,←mul_pow,←mul_pow]
  norm_num

#print axioms cut_cost
end Flandrin.FixedCount.Difference
