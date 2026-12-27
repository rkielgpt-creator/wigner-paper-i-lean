module
public import FixedCountDummy

@[expose] public section

/-! # Uniform cost of the face coordinates -/
noncomputable section
namespace Flandrin.FixedCount.Difference
open Set MeasureTheory Oscillator Dirichlet

variable {m : ℕ} {ε U θ : Vec (m+1)}
  {S P A Z : Finset (Fin (m+1))} {j : Fin (m+1)} {f : Vec (m+1) → ℂ}

theorem omit_one (hε : ∀ i, 0 < ε i) (U : Vec (m+1)) (hf : Continuous f)
    (A : Finset (Fin (m+1))) (θ : Vec (m+1)) (hj : j ∈ Z) (hs : j ∈ S) (hp : j ∉ P) :
    ‖∫ y in band ε U S P, residual f A Z θ y‖ ≤
      32 * ‖∫ y in band ε U S (insert j P), residual f A Z (Function.update θ j 0) y‖ := by
  have h₁ : omitAt j (Function.update θ j 0) = omitAt j θ := by
    ext i
    exact Function.update_of_ne (j.succAbove_ne i) _ _
  have h₂ : (fun i => bandAxis ε U S (insert j P) (j.succAbove i)) =
      (fun i => bandAxis ε U S P (j.succAbove i)) := by
    funext i
    simp [bandAxis,j.succAbove_ne i]
  have h₃ : bandAxis ε U S P j = symCut (ε j) (min 1 (U j)) := by
    simp [bandAxis,hp,hs]
  have h₄ : bandAxis ε U S (insert j P) j = Icc 1 2 := by simp [bandAxis]
  rw [residual_factor hε U hf S P A hj θ,residual_factor hε U hf S (insert j P) A hj,
    h₁,h₂,h₃,h₄,Function.update_self,norm_mul,norm_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (wave_cost (hε j) (θ j)).trans (by linarith only [dummy_cost])

theorem omit_some (hε : ∀ i, 0 < ε i) (U : Vec (m+1)) (hf : Continuous f)
    (A : Finset (Fin (m+1))) (θ : Vec (m+1)) (hz : Z ⊆ S) (hp : P ⊆ Z) :
    ∃ η : Vec (m+1), ‖∫ y in band ε U S ∅, residual f A Z θ y‖ ≤
      32^P.card * ‖∫ y in band ε U S P, residual f A Z η y‖ := by
  induction P using Finset.induction_on with
  | empty => exact ⟨θ,by simp⟩
  | @insert j P hj ih =>
    obtain ⟨hj',hp'⟩ := Finset.insert_subset_iff.mp hp
    obtain ⟨η,hη⟩ := ih hp'
    refine ⟨Function.update η j 0,hη.trans ?_⟩
    rw [Finset.card_insert_of_notMem hj,pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (omit_one hε U hf A η hj' (hz hj') hj) (by positivity)

theorem terminal_band (ε U : Vec (m+1)) (S A : Finset (Fin (m+1))) (ha : A ⊆ S) :
    band ε U S (S \ A) = band ε U A (S \ A) := by
  unfold band
  congr 1
  funext i
  by_cases hi : i ∈ A
  · simp [bandAxis,hi,ha hi]
  · by_cases hs : i ∈ S <;> simp [bandAxis,hi,hs]

theorem omit_all (hε : ∀ i, 0 < ε i) (U : Vec (m+1)) (hf : Continuous f)
    (θ : Vec (m+1)) (ha : A ⊆ S) {B : ℝ} (hb : 0 ≤ B)
    (hg : ∀ (η : Vec (m+1)) (A Z : Finset (Fin (m+1))), Disjoint A Z →
      ‖∫ y in band ε U A Z, residual f A Z η y‖ ≤ B) :
    ‖∫ y in band ε U S ∅, residual f A (S \ A) θ y‖ ≤ 32^(m+1) * B := by
  obtain ⟨η,hη⟩ := omit_some hε U hf A θ (Finset.sdiff_subset (s := S) (t := A))
    (Finset.Subset.refl _)
  rw [terminal_band ε U S A ha] at hη
  have hd : Disjoint A (S \ A) := Finset.disjoint_left.mpr
    (fun _ hi hs => (Finset.mem_sdiff.mp hs).2 hi)
  have hc : (S \ A).card ≤ m+1 := by simpa using Finset.card_le_univ (S \ A)
  exact hη.trans ((mul_le_mul_of_nonneg_left (hg η A (S \ A) hd) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hc) hb))

#print axioms omit_all
end Flandrin.FixedCount.Difference
