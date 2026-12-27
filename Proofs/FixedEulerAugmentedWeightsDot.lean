module
public import FixedEulerFinalDot
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Field
@[expose] public section

/-! Source-only adapter for Paper I intersections supplement Eq. (1.12).
Only the augmented finite probability tuple and application of the already
verified fc:finite lemma are addressed here. No box estimate is asserted. -/

namespace WignerPaperIFixedEuler
namespace Augmented
open Finset
open scoped BigOperators
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def rowArg (b : ι → κ → ℝ) (y : κ → ℝ) (i : ι) : ℝ :=
  ∑ k, b i k * y k

def cubicWeight (energy : ι → ℝ) (b : ι → κ → ℝ) (tau : ℝ) (j : κ) : ℝ :=
  (∑ i, energy i * (b i j)^3) + tau/4

def augWeight (energy : ι → ℝ) (b : ι → κ → ℝ) (tau R : ℝ) (j : κ) :
    Option ι → ℝ
  | none => (tau/4)/R^3
  | some i => (energy i * (b i j)^3)/R^3

def augSlope (b : ι → κ → ℝ) (y : κ → ℝ) : Option ι → ℝ
  | none => 0
  | some i => rowArg b y i

def damping (b : ι → κ → ℝ) (y : κ → ℝ) : ℝ :=
  ∑ i, Real.log (1+(rowArg b y i)^2)

omit [Fintype ι] [Fintype κ] in
theorem augWeight_nonneg (energy : ι → ℝ) (b : ι → κ → ℝ)
    (tau R : ℝ) (j : κ) (hE : ∀ i, 1 ≤ energy i)
    (hb : ∀ i k, 0 ≤ b i k) (htau : 0 ≤ tau) (hR : 0 < R) :
    ∀ i : Option ι, 0 ≤ augWeight energy b tau R j i := by
  intro i
  cases i with
  | none =>
    exact div_nonneg (div_nonneg htau (by norm_num)) (pow_nonneg hR.le 3)
  | some i =>
    exact div_nonneg (mul_nonneg (by linarith [hE i]) (pow_nonneg (hb i j) 3))
      (pow_nonneg hR.le 3)

omit [Fintype κ] in
theorem augWeight_sum (energy : ι → ℝ) (b : ι → κ → ℝ)
    (tau R : ℝ) (j : κ) (hR : 0 < R)
    (hcol : cubicWeight energy b tau j = R^3) :
    ∑ i : Option ι, augWeight energy b tau R j i = 1 := by
  rw [Fintype.sum_option]
  simp only [augWeight]
  rw [← Finset.sum_div, ← add_div]
  rw [add_comm (tau/4)]
  change cubicWeight energy b tau j / R^3 = 1
  rw [hcol]
  exact div_self (pow_ne_zero _ hR.ne')

theorem augSlope_log_sum (b : ι → κ → ℝ) (y : κ → ℝ) :
    ∑ i : Option ι, Real.log (1+(augSlope b y i)^2) = damping b y := by
  rw [Fintype.sum_option]
  simp [augSlope, damping]

theorem node_zero_slope (t : ℝ) : node 0 t = 1 := by simp [node]

theorem H_at_one : H 1 = 1 := by norm_num [H]

/-- This is exactly the right-hand side of Eq. (1.12), before
    identifying the actual third derivative of the rescaled phase. -/
def signedThirdForm (energy : ι → ℝ) (b : ι → κ → ℝ)
    (tau R : ℝ) (j : κ) (y : κ → ℝ) (t : ℝ) : ℝ :=
  2 * ((tau/4)/R^3) * H 1 +
    2 * ∑ i, ((energy i * (b i j)^3)/R^3) * H (node (rowArg b y i) t)

theorem augmented_G_eq (energy : ι → ℝ) (b : ι → κ → ℝ)
    (tau R : ℝ) (j : κ) (y : κ → ℝ) :
    G (augWeight energy b tau R j) (augSlope b y) =
      signedThirdForm energy b tau R j y := by
  funext t
  unfold G signedThirdForm
  rw [Fintype.sum_option]
  simp only [augWeight, augSlope, node_zero_slope]
  ring

/-- Apply the literal verified finite Euler lower bound to the tuple
    of oscillator rows enlarged by the zero-slope cubic atom. The
    precise column equality supplies normalization, not a new premise
    about the desired derivative lower bound. -/
theorem augmented_euler_lower (energy : ι → ℝ) (b : ι → κ → ℝ)
    (tau R : ℝ) (j : κ) (y : κ → ℝ) (h : ℝ)
    (hh : 1 ≤ h) (hE : ∀ i, 1 ≤ energy i)
    (hb : ∀ i k, 0 ≤ b i k) (htau : 0 ≤ tau) (hR : 0 < R)
    (hcol : cubicWeight energy b tau j = R^3)
    (hZ : damping b y ≤ 2*h) :
    ∃ l : Nat, (l:ℝ) ≤ 20010000*h ∧
      |(E^[l]) (signedThirdForm energy b tau R j y) 1| ≥
        Real.exp (-20010000*h^2*Real.log (2*h)) := by
  classical
  have hn := augWeight_nonneg energy b tau R j hE hb htau hR
  have hsum := augWeight_sum energy b tau R j hR hcol
  have hlog : ∑ i : Option ι, Real.log (1+(augSlope b y i)^2) ≤ 2*h := by
    rw [augSlope_log_sum]
    exact hZ
  obtain ⟨l, hl, he⟩ := fc_finite
    (augWeight energy b tau R j) (augSlope b y) h hh hn hsum hlog
  rw [augmented_G_eq] at he
  exact ⟨l, hl, he⟩

#print axioms augWeight_nonneg
#print axioms augWeight_sum
#print axioms augSlope_log_sum
#print axioms augmented_G_eq
#print axioms augmented_euler_lower

end
end Augmented
end WignerPaperIFixedEuler
