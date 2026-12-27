module
public import OpposingByParts

@[expose] public section

/-! Paper I supplement, Lemma 6.2. Uniform decay from the two derivatives. -/
noncomputable section
namespace Flandrin.OpposingByParts
open MeasureTheory Real Set
open scoped Interval ComplexConjugate

variable {a b : ℝ} {z : ℂ} {E E' r r' r'' A A' A'' : ℝ → ℂ}

theorem combine {X C D t p : ℝ} (hp : 0 < p) (hX : 0 ≤ X) (ht : 0 ≤ t)
    (h₀ : X ≤ C) (h₂ : t^2 * X ≤ D * p^2) :
    X ≤ 2*(C+D)/(1+t/p)^2 := by
  have h₁ : (t/p)^2 * X ≤ D := by
    rw [div_pow,div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity)).mpr h₂
  apply (le_div_iff₀ (by positivity)).mpr
  have h : (1+t/p)^2 ≤ 2*(1+(t/p)^2) := by nlinarith only [sq_nonneg (1-t/p)]
  refine (mul_le_mul_of_nonneg_left h hX).trans ?_
  linarith only [h₀,h₁]

theorem decay {B C p : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hp : 1 ≤ p)
    (hE : ∀ x ∈ [[a,b]], HasDerivAt E (E' x) x)
    (hi : IntervalIntegrable E' volume a b)
    (h₀ : ∀ x ∈ [[a,b]], ‖E x‖ = 1)
    (hm : ∀ x ∈ [[a,b]], r x * E' x = z * E x)
    (hr : ∀ x ∈ [[a,b]], HasDerivAt r (r' x) x)
    (hr' : ∀ x ∈ [[a,b]], HasDerivAt r' (r'' x) x) (hr'' : ContinuousOn r'' [[a,b]])
    (hA : ∀ x ∈ [[a,b]], HasDerivAt A (A' x) x)
    (hA' : ∀ x ∈ [[a,b]], HasDerivAt A' (A'' x) x) (hA'' : ContinuousOn A'' [[a,b]])
    (ha : A a = 0) (hb : A b = 0) (ha' : A' a = 0) (hb' : A' b = 0)
    (hrb : ∀ x ∈ [[a,b]], ‖r x‖ ≤ B ∧ ‖r' x‖ ≤ B ∧ ‖r'' x‖ ≤ B)
    (hAb : ∀ x ∈ [[a,b]], ‖A x‖ ≤ C ∧ ‖A' x‖ ≤ C*p ∧ ‖A'' x‖ ≤ C*p^2) :
    ‖∫ x in a..b, A x * E x‖ ≤ 2*(C*|b-a| + 6*B^2*C*|b-a|)/(1+‖z‖/p)^2 := by
  refine combine (by positivity) (norm_nonneg _) (norm_nonneg _) ?_ ?_
  · apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hx' : x ∈ [[a,b]] := Ioc_subset_Icc_self hx
    rw [norm_mul,h₀ x hx',mul_one]
    exact (hAb x hx').1
  · rw [← norm_pow,← norm_mul,twice hE hi hm hr hr' hr'' hA hA' hA'' ha hb ha' hb']
    rw [show 6*B^2*C*|b-a| * p^2 = 6*B^2*(C*p^2)*|b-a| by ring]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hx' : x ∈ [[a,b]] := Ioc_subset_Icc_self hx
    rw [norm_mul,h₀ x hx',mul_one]
    obtain ⟨h₁,h₂,h₃⟩ := hrb x hx'
    obtain ⟨h₄,h₅,h₆⟩ := hAb x hx'
    exact second_norm hB x h₁ h₂ h₃ (h₄.trans (le_mul_of_one_le_right hC (one_le_pow₀ hp)))
      (h₅.trans (mul_le_mul_of_nonneg_left (by nlinarith only [hp]) hC)) h₆

#print axioms decay
end Flandrin.OpposingByParts
