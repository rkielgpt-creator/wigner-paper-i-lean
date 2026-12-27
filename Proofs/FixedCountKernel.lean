module
public import FixedCountStrong
public import FixedCountScalar

@[expose] public section

/-! # Reduction of the oscillator kernels to Proposition 1.3

The only analytic hypothesis in the multiplier implication is the scalar
oscillatory estimate itself. Both its frequency shift and its sign are explicit.
-/
noncomputable section
namespace Flandrin.FixedCount.Oscillator
open Complex MeasureTheory Matrix
open scoped Matrix ComplexConjugate

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι]

def cut (ε M : ι → ℝ) : Set (ι → ℝ) := {t | ∀ i, ε i ≤ |t i| ∧ |t i| ≤ M i}

omit [Fintype ι] in
theorem cut_compact (ε M : ι → ℝ) : IsCompact (cut ε M) := by
  have hc : IsClosed (cut ε M) := by
    have hset : cut ε M = ⋂ i, {t : ι → ℝ | ε i ≤ |t i| ∧ |t i| ≤ M i} := by
      ext t
      simp [cut]
    rw [hset]
    exact isClosed_iInter fun i =>
      (isClosed_le continuous_const (continuous_apply i).abs).inter
        (isClosed_le (continuous_apply i).abs continuous_const)
  exact (isCompact_Icc (a := -M) (b := M)).of_isClosed_subset hc
    fun _ ht => ⟨fun i => (abs_le.mp (ht i).2).1, fun i => (abs_le.mp (ht i).2).2⟩

def core (P : (ι → ℝ) → ℝ) (a : ρ → ι → ℝ) (k : ρ → ℕ) (θ t : ι → ℝ) : ℂ :=
  exp (↑(θ ⬝ᵥ t) * I) * ((∏ j, coeff (k j) (a j ⬝ᵥ t)) * exp (-↑(P t) * I)) / ↑(∏ i, t i)

def kernel (P : (ι → ℝ) → ℝ) (a : ρ → ι → ℝ) (k : ρ → ℕ) (θ ε M : ι → ℝ) :=
  (cut ε M).indicator (core P a k θ)

def scalar (P : (ι → ℝ) → ℝ) (a : ρ → ι → ℝ) (E : ρ → ℝ) (θ t : ι → ℝ) : ℂ :=
  exp (↑(θ ⬝ᵥ t) * I) * exp (↑(-Z (rows a t)/2) + ↑(Ψ (P t) E (rows a t)) * I) / ↑(∏ i, t i)

theorem modulated_core (P : (ι → ℝ) → ℝ) (a : ρ → ι → ℝ) (k : ρ → ℕ)
    (θ ξ t : ι → ℝ) :
    core P a k θ t * exp (↑(ξ ⬝ᵥ t) * I) =
      conj (scalar P a (level ∘ k) (-(θ + ξ + slope a (level ∘ k))) t) := by
  rw [core, product_rows, scalar, div_mul_eq_mul_div, map_div₀, conj_ofReal, map_mul,
    ← exp_conj, ← exp_conj, map_mul, map_add, map_mul,
    conj_ofReal, conj_ofReal, conj_ofReal, conj_I,
    neg_dotProduct, add_dotProduct, add_dotProduct]
  simp only [← exp_add]
  congr 2
  push_cast
  ring

theorem coeff_continuous (k : ℕ) : Continuous (coeff k) := by
  have hs : ∀ s : ℝ, 1-s*I ≠ 0 := fun s => by rw [one_sub_mul_I]; exact exp_ne_zero _
  unfold coeff
  exact Continuous.div₀ (by fun_prop) (by fun_prop) (fun s => pow_ne_zero _ (hs s))

theorem core_continuousOn {P : (ι → ℝ) → ℝ} (hP : Continuous P) (a : ρ → ι → ℝ)
    (k : ρ → ℕ) (θ ε M : ι → ℝ) (hε : ∀ i, 0 < ε i) :
    ContinuousOn (core P a k θ) (cut ε M) := by
  unfold core
  have he : ∀ j, Continuous (fun t => coeff (k j) (a j ⬝ᵥ t)) :=
    fun j => (coeff_continuous (k j)).comp (by fun_prop)
  refine ContinuousOn.div₀ (Continuous.continuousOn ?_) (by fun_prop) ?_
  · fun_prop
  · intro t ht
    exact ofReal_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
     abs_pos.mp ((hε i).trans_le (ht i).1))

theorem kernel_compact (P : (ι → ℝ) → ℝ) (a : ρ → ι → ℝ) (k : ρ → ℕ)
    (θ ε M : ι → ℝ) : HasCompactSupport (kernel P a k θ ε M) :=
  HasCompactSupport.of_support_subset_isCompact (cut_compact ε M) Set.support_indicator_subset

theorem kernel_integrable {P : (ι → ℝ) → ℝ} (hP : Continuous P) (a : ρ → ι → ℝ)
    (k : ρ → ℕ) (θ ε M : ι → ℝ) (hε : ∀ i, 0 < ε i) :
    Integrable (kernel P a k θ ε M) volume :=
  ((core_continuousOn hP a k θ ε M hε).integrableOn_compact
    (cut_compact ε M)).integrable_indicator (cut_compact ε M).measurableSet

theorem fourier_kernel (P : (ι → ℝ) → ℝ) (a : ρ → ι → ℝ) (k : ρ → ℕ) (θ ε M ξ : ι → ℝ) :
    (∫ t, kernel P a k θ ε M t * exp (↑(ξ ⬝ᵥ t) * I)) =
    conj (∫ t in cut ε M, scalar P a (level ∘ k) (-(θ+ξ+slope a (level ∘ k))) t) := by
  rw [← integral_conj, ← integral_indicator (cut_compact ε M).measurableSet]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ cut ε M
  · rw [kernel, Set.indicator_of_mem ht, Set.indicator_of_mem ht, modulated_core]
  · rw [kernel, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, zero_mul]

theorem fourier_kernel_bound (P : (ι → ℝ) → ℝ) (a : ρ → ι → ℝ) (k : ρ → ℕ)
    (θ ε M : ι → ℝ) {C : ℝ}
    (h : ∀ η, ‖∫ t in cut ε M, scalar P a (level ∘ k) η t‖ ≤ C) (ξ : ι → ℝ) :
    ‖∫ t, kernel P a k θ ε M t * exp (↑(ξ ⬝ᵥ t) * I)‖ ≤ C := by
  rw [fourier_kernel, norm_conj]
  exact h _

#print axioms kernel_integrable
#print axioms fourier_kernel_bound
end Flandrin.FixedCount.Oscillator

namespace Flandrin.FixedCount
open Complex MeasureTheory Matrix Oscillator
open scoped Matrix

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι]

/-- Proposition 1.3 as a hypothesis for a fixed pair of finite index sets
and a prescribed bound. The bound in the paper is exp(C m log(2 m)). -/
def ScalarEstimate (ι ρ : Type*) [Fintype ι] [Fintype ρ] (B : ℝ) : Prop :=
  ∀ (T : ι → ι → ι → ℝ) (a : ρ → ι → ℝ) (E : ρ → ℝ) (ε M : ι → ℝ),
    (∀ i j k, T i j k = T j i k) → (∀ i j k, T i j k = T i k j) →
    (∀ i, 0 ≤ T i i i) →
    (∀ i j k, |T i j k| ≤ (T i i i * T j j j * T k k k) ^ (1/3:ℝ)) →
    (∀ j i, 0 ≤ a j i) → (∀ j, 1 ≤ E j) →
    (∀ i, 0 < ε i) → (∀ i, ε i < M i) →
    ∀ η, ‖∫ t in cut ε M, scalar
      (fun s => (∑ i, ∑ j, ∑ k, T i j k * s i * s j * s k) / 12) a E η t‖ ≤ B

namespace FlatData
variable {n : ℕ} (D : FlatData ι n)

theorem continuous_cubic : Continuous D.cubic := by
  have h : D.cubic = fun t => (∑ i, ∑ j, ∑ k, D.T i j k * t i * t j * t k) / 12 :=
    funext D.cubic_tensor
  rw [h]
  fun_prop

/-- Every analytic input for applying transference to an oscillator kernel
follows from the scalar bound and the flat-block hypotheses. -/
theorem kernel_spec {B : ℝ} (h : ScalarEstimate ι ρ B) (a : ρ → ι → ℝ)
    (ha : ∀ j i, 0 ≤ a j i) (k : ρ → ℕ) (θ ε M : ι → ℝ)
    (he : ∀ i, 0 < ε i) (hM : ∀ i, ε i < M i) :
    let H := kernel D.cubic a k θ ε M
    HasCompactSupport H ∧ Integrable H volume ∧
    ∀ ξ, ‖∫ t, H t * exp (↑(ξ ⬝ᵥ t) * I)‖ ≤ B := by
  refine ⟨kernel_compact _ _ _ _ _ _,kernel_integrable D.continuous_cubic _ _ _ _ _ he,
    fourier_kernel_bound _ _ _ _ _ _ ?_⟩
  have hh := h D.T a (level ∘ k) ε M D.tensor_switch D.tensor_swap D.τ_nonneg
    D.tensor_bound ha (fun j => level_ge_one (k j)) he hM
  have hc : D.cubic = fun t => (∑ i, ∑ j, ∑ l, D.T i j l * t i * t j * t l) / 12 :=
    funext D.cubic_tensor
  rw [hc]
  exact hh

#print axioms kernel_spec
end FlatData
end Flandrin.FixedCount
