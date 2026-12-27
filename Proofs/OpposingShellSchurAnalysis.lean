module
public import OpposingShellSchur

@[expose] public section

noncomputable section
namespace Flandrin.OpposingShell
open Real Finset
open scoped ComplexConjugate InnerProductSpace
variable {ι κ τ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Filter Topology

variable {A T : ℤ → E →L[ℂ] E} {C : ℝ}

theorem partial_schur (hA : Bessel A 1)
    (hb : ∀ q i x, ‖T q (A i x)‖ ≤ C * decay (i-q) * ‖A i x‖)
    (s t : Finset ℤ) (x : E) :
    ∑ q ∈ t, ‖T q (∑ i ∈ s, A i x)‖^2 ≤ (C*cost*‖x‖)^2 := by
  have h (q : ℤ) : ‖T q (∑ i ∈ s, A i x)‖ ≤ C*∑ i ∈ s, decay (i-q)*‖A i x‖ := by
    rw [map_sum,Finset.mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [← mul_assoc]
    exact hb q i x
  calc
    _ ≤ ∑ q ∈ t, (C*∑ i ∈ s, decay (i-q)*‖A i x‖)^2 :=
      sum_le_sum fun q _ => pow_le_pow_left₀ (norm_nonneg _) (h q) 2
    _ = C^2 * ∑ q ∈ t, (∑ i ∈ s, decay (i-q)*‖A i x‖)^2 := by
      simp only [mul_pow]
      exact (Finset.mul_sum _ _ _).symm
    _ ≤ C^2 * (cost^2 * ∑ i ∈ s, ‖A i x‖^2) :=
      mul_le_mul_of_nonneg_left (decay_schur s t (fun i => ‖A i x‖)) (sq_nonneg _)
    _ ≤ C^2 * (cost^2 * (1*‖x‖)^2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hA.square _ _) (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by ring

theorem annular_schur (hA : Bessel A 1) (hcover : ∀ x, HasSum (fun i => A i x) x)
    (hC : 0 ≤ C) (hb : ∀ q i x, ‖T q (A i x)‖ ≤ C * decay (i-q) * ‖A i x‖) :
    Bessel T (C*cost) := by
  refine ⟨mul_nonneg hC cost_nonneg,?_⟩
  intro t x
  have hs : Tendsto (fun s : Finset ℤ => ∑ i ∈ s, A i x) atTop (𝓝 x) :=
    hcover x
  have ht : Tendsto (fun s : Finset ℤ => ∑ q ∈ t, ‖T q (∑ i ∈ s, A i x)‖^2)
      atTop (𝓝 (∑ q ∈ t, ‖T q x‖^2)) :=
    tendsto_finsetSum t fun q _ => (((T q).continuous.tendsto _).comp hs).norm.pow 2
  exact le_of_tendsto ht (Eventually.of_forall fun s => partial_schur hA hb s t x)

end Flandrin.OpposingShell
