module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
Paper I supplement, Lemma 6.2. Two integrations by parts in W,
including the uniform second-order decay at low and high frequency.
A multiplier r satisfies r E' = z E. For an oscillatory exponential,
z is the imaginary frequency and r is the reciprocal phase derivative.
The estimate does not divide by the frequency, so includes z = 0.
-/
noncomputable section
namespace Flandrin.OpposingByParts
open MeasureTheory Real Set
open scoped Interval ComplexConjugate

variable {a b : ℝ} {z : ℂ} {E E' r r' r'' A A' A'' : ℝ → ℂ}

theorem once (hE : ∀ x ∈ [[a,b]], HasDerivAt E (E' x) x)
    (hi : IntervalIntegrable E' volume a b)
    (hr : ∀ x ∈ [[a,b]], r x * E' x = z * E x)
    {D : ℝ → ℂ} (hD : ∀ x ∈ [[a,b]], HasDerivAt (fun y => r y * A y) (D x) x)
    (hd : IntervalIntegrable D volume a b) (ha : A a = 0) (hb : A b = 0) :
    z * (∫ x in a..b, A x * E x) = -(∫ x in a..b, D x * E x) := by
  rw [← intervalIntegral.integral_const_mul]
  have he : EqOn (fun x => z * (A x * E x)) (fun x => r x * A x * E' x) [[a,b]] := by
    intro x hx
    change z * (A x * E x) = r x * A x * E' x
    rw [mul_left_comm, ← hr x hx]
    ring
  rw [intervalIntegral.integral_congr he,
    intervalIntegral.integral_mul_deriv_eq_deriv_mul hD hE hd hi,ha,hb]
  ring

def first (r r' A A' : ℝ → ℂ) (x : ℝ) : ℂ := r' x * A x + r x * A' x

def second (r r' r'' A A' A'' : ℝ → ℂ) (x : ℝ) : ℂ :=
  r' x * first r r' A A' x +
  r x * ((r'' x * A x + r' x * A' x) + (r' x * A' x + r x * A'' x))

theorem twice (hE : ∀ x ∈ [[a,b]], HasDerivAt E (E' x) x)
    (hi : IntervalIntegrable E' volume a b)
    (hm : ∀ x ∈ [[a,b]], r x * E' x = z * E x)
    (hr : ∀ x ∈ [[a,b]], HasDerivAt r (r' x) x)
    (hr' : ∀ x ∈ [[a,b]], HasDerivAt r' (r'' x) x) (hr'' : ContinuousOn r'' [[a,b]])
    (hA : ∀ x ∈ [[a,b]], HasDerivAt A (A' x) x)
    (hA' : ∀ x ∈ [[a,b]], HasDerivAt A' (A'' x) x) (hA'' : ContinuousOn A'' [[a,b]])
    (ha : A a = 0) (hb : A b = 0) (ha' : A' a = 0) (hb' : A' b = 0) :
    z^2 * (∫ x in a..b, A x * E x) = (∫ x in a..b, second r r' r'' A A' A'' x * E x) := by
  have cr : ContinuousOn r [[a,b]] := fun x hx => (hr x hx).continuousAt.continuousWithinAt
  have cr' : ContinuousOn r' [[a,b]] := fun x hx => (hr' x hx).continuousAt.continuousWithinAt
  have cA : ContinuousOn A [[a,b]] := fun x hx => (hA x hx).continuousAt.continuousWithinAt
  have cA' : ContinuousOn A' [[a,b]] := fun x hx => (hA' x hx).continuousAt.continuousWithinAt
  have c₁ : ContinuousOn (first r r' A A') [[a,b]] :=
    (cr'.mul cA).add (cr.mul cA')
  have c₂ : ContinuousOn (second r r' r'' A A' A'') [[a,b]] :=
    (cr'.mul c₁).add (cr.mul (((hr''.mul cA).add (cr'.mul cA')).add
      ((cr'.mul cA').add (cr.mul hA''))))
  have d₁ (x : ℝ) (hx : x ∈ [[a,b]]) :
      HasDerivAt (fun y => r y * A y) (first r r' A A' x) x :=
    (hr x hx).fun_mul (hA x hx)
  have d₂ (x : ℝ) (hx : x ∈ [[a,b]]) :
      HasDerivAt (fun y => r y * first r r' A A' y) (second r r' r'' A A' A'' x) x :=
    (hr x hx).fun_mul (((hr' x hx).fun_mul (hA x hx)).add
      ((hr x hx).fun_mul (hA' x hx)))
  have e₁ := once hE hi hm d₁ c₁.intervalIntegrable ha hb
  have e₂ := once hE hi hm (A := first r r' A A') d₂ c₂.intervalIntegrable
    (by simp [first,ha,ha']) (by simp [first,hb,hb'])
  rw [sq,mul_assoc,e₁,mul_neg,e₂,neg_neg]

theorem second_norm {B C : ℝ} (hB : 0 ≤ B) (x : ℝ)
    (hr : ‖r x‖ ≤ B) (hr' : ‖r' x‖ ≤ B) (hr'' : ‖r'' x‖ ≤ B)
    (hA : ‖A x‖ ≤ C) (hA' : ‖A' x‖ ≤ C) (hA'' : ‖A'' x‖ ≤ C) :
    ‖second r r' r'' A A' A'' x‖ ≤ 6*B^2*C := by
  have prod {u v : ℂ} (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ C) : ‖u*v‖ ≤ B*C := by
    rw [norm_mul]
    exact mul_le_mul hu hv (norm_nonneg _) hB
  have h₁ : ‖first r r' A A' x‖ ≤ B*C + B*C :=
    (norm_add_le _ _).trans (add_le_add (prod hr' hA) (prod hr hA'))
  have h₂ := (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (prod hr'' hA) (prod hr' hA')))
    ((norm_add_le _ _).trans (add_le_add (prod hr' hA') (prod hr hA''))))
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul hr' h₁ (norm_nonneg _) hB)
    (mul_le_mul hr h₂ (norm_nonneg _) hB)).trans ?_
  exact le_of_eq (by ring)

#print axioms twice
#print axioms second_norm
end Flandrin.OpposingByParts
