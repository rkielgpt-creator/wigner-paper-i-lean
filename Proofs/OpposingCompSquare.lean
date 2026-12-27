module
public import OpposingCompSplit

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

open Filter

variable {M a b c d x y C D : ℝ} {w u : ℕ} {T : Finset Triple} {A : Blocks}

theorem square_join {I : Finset ℤ} {F G : ℤ → ℕ → positiveEnergy → positiveEnergy → ℂ}
    {B : ℤ → ℤ → ℕ → positiveEnergy → positiveEnergy → ℂ}
    (hg : SquarePair I G D) (hc : 0 ≤ C) (hb : ∀ k, SquarePair I (B k) (C*tail k))
    (h : ∀ i ℓ v f, HasSum (fun k => B k i ℓ v f) (F i ℓ v f - G i ℓ v f)) :
    SquarePair I F (D+C*tailCost) := by
  refine ⟨add_nonneg hg.1 (mul_nonneg hc tailCost_nonneg),?_⟩
  intro ℓ v f
  let R := √(∑ i ∈ I, ‖v i‖^2)*‖f‖
  have hR : 0 ≤ R := by unfold R; positivity
  have hh : HasSum (fun k => ∑ i ∈ I, B k i ℓ (v i) f)
      ((∑ i ∈ I, F i ℓ (v i) f) - ∑ i ∈ I, G i ℓ (v i) f) := by
    rw [← Finset.sum_sub_distrib]
    exact hasSum_sum (fun i _ => h i ℓ (v i) f)
  have h₁ : ‖(∑ i ∈ I, F i ℓ (v i) f) - ∑ i ∈ I, G i ℓ (v i) f‖ ≤ C*tailCost*R := by
    apply le_of_tendsto hh.norm
    refine Eventually.of_forall fun K => (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => (hb k).2 ℓ v f).trans ?_
    rw [← Finset.sum_mul,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (tail_sum K) hc) hR
  rw [add_mul,add_comm (D*_)]
  exact (norm_le_norm_sub_add _ (∑ i ∈ I, G i ℓ (v i) f)).trans (add_le_add h₁ (hg.2 ℓ v f))

def totalCost (C : ℝ) (w u : ℕ) :=
  (C*gainCost*(((w:ℝ)+1)*overlapFactor u) + errorCost (2*C) (overlapFactor w)) +
  errorCost C 1*tailCost

/-- Unrestricted original scalar block pairs, with no extra cutoffs in
the conclusion. At large M, the Dρ loss and the off-frequency estimate
need only one inverse power of M after interpolation. -/
theorem uncut_square (hM : 0 < M) (hC : 0 ≤ C) (hs : ∀ p ∈ T, 1 ≤ (dyadicParams M p).M)
    (ha : 0 < a) (hw : b ≤ a*2^w) (hc : 0 < c) (ht : d ≤ c*4^w)
    (hx : 0 < x) (hy : y ≤ x*2^u)
    (hi : Input M a b T A) (h : Strong M C T A) (hl : Lost M c d C T A)
    (ho : Off M c d x y C T A) (I : Finset ℤ) :
    SquarePair I (orderPair T (applyPair A)) (totalCost C w u) := by
  have hw' := hw.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ 4) w) ha.le)
  have h₁ := raw_square hM hC ha hw' hc ht hx hy I h
  have h₂ := defect_square hM hC hs ha hw h hi hl I
  have he : 0 ≤ errorCost C 1 := by
    have := gridCost_pos
    have := rootCost_pos
    unfold errorCost
    positivity
  exact square_join (h₁.add h₂) he
    (B:=fun k => orderPair T (applyPair (offOp M c d x y k A)))
    (fun k => off_square hM hC hs h ho k I) (partition_pair hi c d x y)

#print axioms uncut_square

end Flandrin.OpposingTemporal.Stationary.Low.Comparable

