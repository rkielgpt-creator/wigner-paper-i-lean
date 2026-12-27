module
public import OpposingByPartsDecay

@[expose] public section

/-!
Paper I supplement, Lemma 6.2. Reciprocal of the normalized derivative
of the phase difference, with all derivative bounds needed below.
-/
noncomputable section
namespace Flandrin.OpposingByParts
open MeasureTheory Real Set
open scoped Interval ComplexConjugate

def reciprocalD (d u : ℝ → ℝ) (x : ℝ) : ℝ := -u x * (d x)⁻¹^2
def reciprocalDD (d u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  -v x * (d x)⁻¹^2 + -u x * (2 * (d x)⁻¹ * reciprocalD d u x)

def rcost (m D : ℝ) : ℝ :=
  m⁻¹ + D*m⁻¹^2 + (D*m⁻¹^2 + D*(2*m⁻¹*(D*m⁻¹^2)))

variable {d u v : ℝ → ℝ} {x a b m D : ℝ}

theorem rcost_nonneg (hm : 0 < m) (hD : 0 ≤ D) : 0 ≤ rcost m D := by
  unfold rcost
  positivity

theorem reciprocal_deriv (hd : HasDerivAt d (u x) x) (hn : d x ≠ 0) :
    HasDerivAt (fun y => (d y)⁻¹) (reciprocalD d u x) x := by
  rw [reciprocalD,inv_pow,← div_eq_mul_inv]
  exact hd.inv hn

theorem reciprocal_deriv' (hd : HasDerivAt d (u x) x) (hu : HasDerivAt u (v x) x) (hn : d x ≠ 0) :
    HasDerivAt (reciprocalD d u) (reciprocalDD d u v x) x := by
  have h := hu.neg.fun_mul ((reciprocal_deriv hd hn).fun_pow 2)
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.neg_apply] at h
  exact h

theorem reciprocal_continuous (hd : ContinuousOn d [[a,b]]) (hu : ContinuousOn u [[a,b]])
    (hv : ContinuousOn v [[a,b]]) (hn : ∀ x ∈ [[a,b]], d x ≠ 0) :
    ContinuousOn (reciprocalDD d u v) [[a,b]] := by
  have hi := hd.inv₀ hn
  have hj : ContinuousOn (reciprocalD d u) [[a,b]] := hu.neg.mul (hi.pow 2)
  exact (hv.neg.mul (hi.pow 2)).add (hu.neg.mul ((continuousOn_const.mul hi).mul hj))

theorem reciprocal_bound (hm : 0 < m) (hD : 0 ≤ D)
    (hd : m ≤ |d x|) (hu : |u x| ≤ D) (hv : |v x| ≤ D) :
    |(d x)⁻¹| ≤ rcost m D ∧ |reciprocalD d u x| ≤ rcost m D ∧
      |reciprocalDD d u v x| ≤ rcost m D := by
  have h₀ : |(d x)⁻¹| ≤ m⁻¹ := by
    rw [abs_inv]
    exact (inv_le_inv₀ (hm.trans_le hd) hm).mpr hd
  have h₁ : |reciprocalD d u x| ≤ D*m⁻¹^2 := by
    rw [reciprocalD,abs_mul,abs_neg,abs_pow]
    exact mul_le_mul hu (pow_le_pow_left₀ (abs_nonneg _) h₀ 2) (sq_nonneg _) hD
  have h₂ : |reciprocalDD d u v x| ≤ D*m⁻¹^2 + D*(2*m⁻¹*(D*m⁻¹^2)) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_neg,abs_pow]
      exact mul_le_mul hv (pow_le_pow_left₀ (abs_nonneg _) h₀ 2) (sq_nonneg _) hD
    · rw [abs_mul,abs_neg,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul hu (mul_le_mul (mul_le_mul_of_nonneg_left h₀ (by norm_num)) h₁
        (abs_nonneg _) (by positivity)) (by positivity) hD
  unfold rcost
  exact ⟨h₀.trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))),
    h₁.trans ((le_add_of_nonneg_left (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))),
    h₂.trans (le_add_of_nonneg_left (by positivity))⟩

#print axioms reciprocal_deriv'
#print axioms reciprocal_bound
end Flandrin.OpposingByParts
