module
public import OpposingShellSeparation

@[expose] public section

noncomputable section
namespace Flandrin.OpposingShell
open Real Finset
open scoped ComplexConjugate InnerProductSpace
variable {ι κ τ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory ContinuousLinearMap
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable {R k M : ℝ} {w : ℕ}

/-- The frequency scale is M/L_q = √(M/q) for q = 2^i. -/
def frequency (M : ℝ) (i : ℤ) := M / radius M i

theorem frequency_pos (hM : 0 < M) (i : ℤ) : 0 < frequency M i :=
  div_pos hM (radius_pos hM i)

theorem frequency_mul (hM : 0 < M) (i : ℤ) : frequency M i * radius M i = M :=
  div_mul_cancel₀ _ (radius_pos hM i).ne'

def rate (C a M : ℝ) (N : ℕ) := C / ((a/2)^(N+4)*M^N)

theorem rate_nonneg {C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hM : 0 < M) (N : ℕ) :
    0 ≤ rate C a M N := by unfold rate; positivity

/-- The convolution estimates only require a single Schwartz bound at
order N+4, expressed here in physical units. -/
def KernelDecay (M C : ℝ) (N : ℕ) (K : ℤ → X → ℂ) :=
  ∀ q z, ‖K q z‖ * (1+frequency M q*‖z‖)^(N+4) ≤ C*(frequency M q)^4

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem KernelDecay.bound {a C : ℝ} {N : ℕ} {K : ℤ → X → ℂ}
    (h : KernelDecay M C N K) (hM : 0 < M) (ha : 0 < a) {i q : ℤ} {z : X}
    (hz : a/2*edgeRadius M i q ≤ ‖z‖) :
    ‖K q z‖ ≤ rate C a M N / edgeRadius M i q^4 := by
  let B := frequency M q
  let L := edgeRadius M i q
  have hb : 0 < B := frequency_pos hM q
  have hl : 0 < L := edge_pos hM i q
  have hs : B*radius M q = M := frequency_mul hM q
  have h₀ : M ≤ B*L := hs.ge.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hb.le)
  have h₁ : a/2*B*L ≤ 1+B*‖z‖ := by
    calc
      _ = B*(a/2*L) := by ring
      _ ≤ B*‖z‖ := mul_le_mul_of_nonneg_left hz hb.le
      _ ≤ _ := le_add_of_nonneg_left zero_le_one
  have h₂ : a/2*M ≤ 1+B*‖z‖ := by
    rw [mul_assoc] at h₁
    exact (mul_le_mul_of_nonneg_left h₀ (by positivity)).trans h₁
  have he : (a/2*M)^N*(a/2*B*L)^4 ≤ (1+B*‖z‖)^(N+4) := by
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h₂ N)
      (pow_le_pow_left₀ (by positivity) h₁ 4) (by positivity) (by positivity)
  change ‖K q z‖ ≤ (C / ((a/2)^(N+4)*M^N)) / L^4
  rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (pow_pos hb 4)
  calc
    _ = ‖K q z‖ * ((a/2*M)^N*(a/2*B*L)^4) := by rw [pow_add,mul_pow _ _ N];ring
    _ ≤ ‖K q z‖ * (1+B*‖z‖)^(N+4) := mul_le_mul_of_nonneg_left he (norm_nonneg _)
    _ ≤ _ := h q z

end Flandrin.OpposingShell
