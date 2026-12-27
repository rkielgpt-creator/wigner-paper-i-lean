module
public import OpposingTemporalRefined

@[expose] public section

/-!
Scalar two-jets along a critical branch. The numerator and denominator
of the mixed derivative are built out of bounded coefficient jets. Two
derivatives of their identity are taken by the ordinary product rule.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set

structure TwoJet where
  val : ℝ → ℝ
  d : ℝ → ℝ
  dd : ℝ → ℝ
  deriv : ∀ w, HasDerivAt val (d w) w
  deriv₂ : ∀ w, HasDerivAt d (dd w) w

namespace TwoJet

def bounded (A : TwoJet) (M w : ℝ) :=
  |A.val w| ≤ M ∧ |A.d w| ≤ M ∧ |A.dd w| ≤ M

def add (A B : TwoJet) : TwoJet where
  val := fun w => A.val w+B.val w
  d := fun w => A.d w+B.d w
  dd := fun w => A.dd w+B.dd w
  deriv := fun w => (A.deriv w).add (B.deriv w)
  deriv₂ := fun w => (A.deriv₂ w).add (B.deriv₂ w)

def times (A B : TwoJet) : TwoJet where
  val := fun w => A.val w*B.val w
  d := fun w => A.d w*B.val w + A.val w*B.d w
  dd := fun w => A.dd w*B.val w + A.d w*B.d w + (A.d w*B.d w + A.val w*B.dd w)
  deriv := fun w => (A.deriv w).fun_mul (B.deriv w)
  deriv₂ := fun w => ((A.deriv₂ w).fun_mul (B.deriv w)).add
    ((A.deriv w).fun_mul (B.deriv₂ w))

def scale (A : TwoJet) (r : ℝ) : TwoJet where
  val := fun w => r*A.val w
  d := fun w => r*A.d w
  dd := fun w => r*A.dd w
  deriv := fun w => (A.deriv w).const_mul r
  deriv₂ := fun w => (A.deriv₂ w).const_mul r

variable {A B : TwoJet} {M N w : ℝ}

theorem agree (h : ∀ w, A.val w = B.val w) : A.d = B.d ∧ A.dd = B.dd := by
  have h₀ : A.val = B.val := funext h
  have h₁ : A.d = B.d := by
    funext w
    rw [← (A.deriv w).deriv,← (B.deriv w).deriv,h₀]
  refine ⟨h₁,?_⟩
  funext w
  rw [← (A.deriv₂ w).deriv,← (B.deriv₂ w).deriv,h₁]

theorem bounded.add (hA : A.bounded M w) (hB : B.bounded N w) : (A.add B).bounded (M+N) w :=
  ⟨(abs_add_le _ _).trans (add_le_add hA.1 hB.1),
    (abs_add_le _ _).trans (add_le_add hA.2.1 hB.2.1),
    (abs_add_le _ _).trans (add_le_add hA.2.2 hB.2.2)⟩

theorem bounded.times (hA : A.bounded M w) (hB : B.bounded M w) :
    (A.times B).bounded (4*M^2) w := by
  have prod {u v : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ M) : |u*v| ≤ M^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
  refine ⟨(prod hA.1 hB.1).trans (by linarith [sq_nonneg M]),?_,?_⟩
  · exact (abs_add_le _ _).trans ((add_le_add (prod hA.2.1 hB.1) (prod hA.1 hB.2.1)).trans
      (by linarith [sq_nonneg M]))
  · exact (abs_add_le _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add (prod hA.2.2 hB.1) (prod hA.2.1 hB.2.1)))
      ((abs_add_le _ _).trans (add_le_add (prod hA.2.1 hB.2.1) (prod hA.1 hB.2.2)))).trans
      (le_of_eq (by ring)))

theorem bounded.cross {U V : TwoJet} (hA : A.bounded M w) (hB : B.bounded M w)
    (hU : U.bounded M w) (hV : V.bounded M w) :
    ((A.times B).add (U.times V)).bounded (8*M^2) w := by
  rw [show 8*M^2 = 4*M^2+4*M^2 by ring]
  exact (hA.times hB).add (hU.times hV)

end TwoJet
end Flandrin.OpposingTemporal.Stationary
