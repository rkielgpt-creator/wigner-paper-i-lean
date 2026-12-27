module
public import OpposingShellDouble

@[expose] public section

noncomputable section
namespace Flandrin.OpposingShell
open Real Finset
open scoped ComplexConjugate InnerProductSpace
variable {ι κ τ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]


def decay (i : ℤ) : ℝ := (1/2:ℝ)^i.natAbs
def cost : ℝ := ∑' i : ℤ, decay i

theorem decay_pos (i : ℤ) : 0 < decay i := by unfold decay; positivity

theorem decay_summable : Summable decay := by
  rw [summable_int_iff_summable_nat_and_neg]
  have h : Summable (fun i : ℕ => (1/2:ℝ)^i) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  constructor <;> simpa [decay] using h

theorem cost_nonneg : 0 ≤ cost := tsum_nonneg fun i => (decay_pos i).le

theorem decay_bound (s : Finset ℤ) {p : ℤ → ℤ} (hp : Function.Injective p) :
    ∑ i ∈ s, decay (p i) ≤ cost := by
  rw [← sum_image hp.injOn]
  exact decay_summable.sum_le_tsum _ fun _ _ => (decay_pos _).le

theorem decay_row (s : Finset ℤ) (q : ℤ) (u : ℤ → ℝ) :
    (∑ i ∈ s, decay (i-q)*u i)^2 ≤ cost*∑ i ∈ s, decay (i-q)*u i^2 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => √(decay (i-q)))
    (fun i => √(decay (i-q))*u i)
  have he (i : ℤ) : √(decay (i-q))* (√(decay (i-q))*u i) = decay (i-q)*u i := by
    rw [← mul_assoc,← sq,sq_sqrt (decay_pos _).le]
  simp only [he,mul_pow,sq_sqrt (decay_pos _).le] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (decay_bound s (p:=fun i => i-q) (by intro i j h;dsimp only at h;omega))
    (sum_nonneg fun _ _ => mul_nonneg (decay_pos _).le (sq_nonneg _)))

theorem decay_schur (s t : Finset ℤ) (u : ℤ → ℝ) :
    ∑ q ∈ t, (∑ i ∈ s, decay (i-q)*u i)^2 ≤ cost^2*∑ i ∈ s, u i^2 := by
  refine (sum_le_sum (fun q _ => decay_row s q u)).trans ?_
  rw [← Finset.mul_sum,sum_comm,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ cost_nonneg
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (decay_bound t (p:=fun q => i-q)
    (by intro q j h;dsimp only at h;omega)) (sq_nonneg _)

end Flandrin.OpposingShell
