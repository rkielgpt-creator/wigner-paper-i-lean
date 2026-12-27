module
public import OpposingNonstationary

@[expose] public section

/-! Paper I supplement, Lemma 6.2. Differentiate the Gram amplitude. -/
noncomputable section
namespace Flandrin.OpposingTemporal
open MeasureTheory Real Set
open Flandrin.OpposingByParts
open scoped Interval ComplexConjugate

def amplitude (a b C p : ℝ) (A : ℝ → ℂ) : Prop :=
  ∃ A' A'' : ℝ → ℂ,
    (∀ x ∈ [[a,b]], HasDerivAt A (A' x) x) ∧
    (∀ x ∈ [[a,b]], HasDerivAt A' (A'' x) x) ∧ ContinuousOn A'' [[a,b]] ∧
    A a = 0 ∧ A b = 0 ∧ A' a = 0 ∧ A' b = 0 ∧
    ∀ x ∈ [[a,b]], ‖A x‖ ≤ C ∧ ‖A' x‖ ≤ C*p ∧ ‖A'' x‖ ≤ C*p^2

variable {a b C p : ℝ} {A B : ℝ → ℂ}

theorem amplitude.conjugate (hA : amplitude a b C p A) :
    amplitude a b C p (fun x => conj (A x)) := by
  obtain ⟨U,V,hU,hV,hc,h₀,h₁,h₂,h₃,hb⟩ := hA
  refine ⟨fun x => conj (U x),fun x => conj (V x),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun x hx => Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x (hU x hx)
  · exact fun x hx => Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x (hV x hx)
  · exact Complex.conjCLE.continuous.comp_continuousOn hc
  · simp only [h₀,map_zero]
  · simp only [h₁,map_zero]
  · simp only [h₂,map_zero]
  · simp only [h₃,map_zero]
  · intro x hx
    simp only [Complex.norm_conj]
    exact hb x hx

theorem amplitude.mul (hp : 0 ≤ p)
    (hA : amplitude a b C p A) (hB : amplitude a b C p B) :
    amplitude a b (4*C^2) p (fun x => A x * B x) := by
  obtain ⟨U,V,hU,hV,hc,h₀,h₁,h₂,h₃,hb⟩ := hA
  obtain ⟨Y,Z,hY,hZ,hz,_,_,_,_,ht⟩ := hB
  let T (x : ℝ) := U x * B x + A x * Y x
  let R (x : ℝ) := (V x * B x + U x * Y x) + (U x * Y x + A x * Z x)
  refine ⟨T,R,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun x hx => (hU x hx).fun_mul (hY x hx)
  · exact fun x hx => ((hV x hx).fun_mul (hY x hx)).add ((hU x hx).fun_mul (hZ x hx))
  · have cA : ContinuousOn A [[a,b]] := fun x hx => (hU x hx).continuousAt.continuousWithinAt
    have cB : ContinuousOn B [[a,b]] := fun x hx => (hY x hx).continuousAt.continuousWithinAt
    have cU : ContinuousOn U [[a,b]] := fun x hx => (hV x hx).continuousAt.continuousWithinAt
    have cY : ContinuousOn Y [[a,b]] := fun x hx => (hZ x hx).continuousAt.continuousWithinAt
    exact ((hc.mul cB).add (cU.mul cY)).add ((cU.mul cY).add (cA.mul hz))
  · simp only [h₀,zero_mul]
  · simp only [h₁,zero_mul]
  · simp [T,h₂,h₀]
  · simp [T,h₃,h₁]
  · intro x hx
    obtain ⟨hA,hU,hV⟩ := hb x hx
    obtain ⟨hB,hY,hZ⟩ := ht x hx
    have prod {r s : ℂ} {X W : ℝ} (h : ‖r‖ ≤ X) (k : ‖s‖ ≤ W) : ‖r*s‖ ≤ X*W := by
      rw [norm_mul]
      exact mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h)
    refine ⟨(prod hA hB).trans ?_,?_,?_⟩
    · nlinarith only [sq_nonneg C]
    · refine ((norm_add_le _ _).trans (add_le_add (prod hU hB) (prod hA hY))).trans ?_
      linarith only [mul_nonneg (sq_nonneg C) hp]
    · refine ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (prod hV hB) (prod hU hY)))
        ((norm_add_le _ _).trans (add_le_add (prod hU hY) (prod hA hZ))))).trans ?_
      exact le_of_eq (by ring)

#print axioms amplitude.conjugate
#print axioms amplitude.mul
end Flandrin.OpposingTemporal
