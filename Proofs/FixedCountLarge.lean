module
public import FixedCountBand

@[expose] public section

/-! # Decay survives every smaller-coordinate difference -/
noncomputable section
namespace Flandrin.FixedCount.Difference
open MeasureTheory Set Oscillator Oscillation
open WignerPaperIFixedEuler.Augmented (rescaledCubic cubicWeight)
variable {ρ : Type*} [Fintype ρ] {m : ℕ}
variable {T : Fin (m+1) → Fin (m+1) → Fin (m+1) → ℝ} {E : ρ → ℝ}
  {a : ρ → Vec (m+1)} {U s l u : Vec (m+1)}

theorem Normal.masked_box (H : Normal T E a U) (hs : ∀ i, 0 < s i) (h : SignedBox s l u)
    (S : Finset (Fin (m+1))) (θ : Vec (m+1)) {j : Fin (m+1)} (hj : j ∉ S)
    (hu : 1 < U j) (hr : 1 ≤ s j) (hh : threshold*((m:ℝ)+1) ≤ height (s j)) :
    ‖∫ y in Icc l u, linearKernel θ y * multiplier T E a (mask S y)‖ ≤
      3 * Real.exp (-height (s j)/2) := by
  simp_rw [masked_scalar]
  have he : retain S j = 1 := by simp [retain,hj]
  have hn : ∀ i k, 0 ≤ rowScale (retain S) a i k := fun i k =>
    mul_nonneg (retain_nonneg _ _) (H.nonneg i k)
  have ht : 0 ≤ tensorScale (retain S) T j j j := by
    simpa only [tensorScale,he,one_mul] using H.tau j
  have hc : columnSq (rowScale (retain S) a) j = 1 ∨
      cubicWeight E (rowScale (retain S) a) (tensorScale (retain S) T j j j) j = 1 := by
    rw [column_scale,weight_scale,he,one_pow,one_pow,one_mul,one_mul]
    exact H.active j hu
  exact (fc_box _ _ _ _ hs h H.energy hn j ht hc).2 hr hh

theorem Normal.large_box (H : Normal T E a U) (hs : ∀ i, 0 < s i) (h : SignedBox s l u)
    (A Z : Finset (Fin (m+1))) (θ : Vec (m+1)) {j : Fin (m+1)} (hj : j ∉ A ∪ Z)
    (hu : 1 < U j) (hr : 1 ≤ s j) (hh : threshold*((m:ℝ)+1) ≤ height (s j)) :
    ‖∫ y in Icc l u, residual (multiplier T E a) A Z θ y‖ ≤
      2^(m+1) * (3 * Real.exp (-height (s j)/2)) := by
  let f := fun (B : Finset (Fin (m+1))) (y : Vec (m+1)) =>
    linearKernel θ y * multiplier T E a (mask (B ∪ Z) y)
  have he : residual (multiplier T E a) A Z θ = fun y =>
      ∑ B ∈ A.powerset, (-1:ℂ)^B.card * f B y := by
    funext y
    simp only [residual,processed,delta,mask_union,Finset.mul_sum,f,mul_left_comm]
  have hi (B : Finset (Fin (m+1))) : IntegrableOn (f B) (Icc l u) := by
    unfold f
    simp_rw [masked_scalar]
    exact (scalar_continuousOn (by unfold rescaledCubic;fun_prop) _ _ _
      (fun y hy i => abs_pos.mp ((hs i).trans_le (signed_mem hs h hy i).1))).integrableOn_compact
        isCompact_Icc
  rw [he,integral_finsetSum _ (fun B _ => (hi B).const_mul _)]
  apply (norm_sum_le_of_le _ (n := fun _ => 3*Real.exp (-height (s j)/2)) ?_).trans
  · rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    have hA : A.card ≤ m+1 := by simpa using Finset.card_le_univ A
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hA) (by positivity)
  · intro B hB
    have hJ : j ∉ B ∪ Z := fun hj' => hj ((Finset.union_subset_union
      (Finset.mem_powerset.mp hB) (Finset.Subset.refl Z)) hj')
    rw [integral_const_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact H.masked_box hs h _ _ hJ hu hr hh

#print axioms Normal.large_box
end Flandrin.FixedCount.Difference
