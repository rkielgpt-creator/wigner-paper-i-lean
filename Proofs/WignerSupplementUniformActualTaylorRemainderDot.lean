module
public import WignerSupplementUniformActualPureSquareDot
public import Mathlib.Analysis.Calculus.Taylor

@[expose] public section

/-! Actual finite Taylor remainder bound on a genuine fixed
interval, for every finite derivative order of every member
of an arbitrary parameter family. The coefficients are actual
ordinary Taylor coefficients (factorial normalization), and
the finite polynomial is the same Fin-indexed sum used by
the finite Vandermonde sample reconstruction. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Set
open scoped ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def paperFiniteOrdinaryTaylorPolynomialDot (f : ℝ→E) (N : ℕ) (t : ℝ) : E :=
  ∑ k : Fin (N+1), t^k.val • ordinaryTaylorCoeffDot f k.val

/-- The actual Mathlib one-sided Taylor bound, with the weaker
but sufficient constant M instead of M/N!. -/
theorem paperFiniteTaylorRemainder_nonneg_dot
    (f : ℝ→E) (N : ℕ) (r M : ℝ) (hr : 0<r) (hM : 0≤M)
    (hSmooth : ∀ t∈Icc (0:ℝ) r, ContDiffAt ℝ ∞ f t)
    (hBound : ∀ t∈Icc (0:ℝ) r, ‖iteratedDeriv (N+1) f t‖≤M)
    (t : ℝ) (ht : t∈Icc (0:ℝ) r) :
    ‖f t-paperFiniteOrdinaryTaylorPolynomialDot f N t‖≤M*t^(N+1) := by
  let I := Icc (0:ℝ) r
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hr
  have hSmoothOn : ContDiffOn ℝ (N+1) f I :=
    fun x hx => ((hSmooth x hx).of_le (by simp)).contDiffWithinAt
  have hDerivWithin (x : ℝ) (hx : x∈I) :
      ‖iteratedDerivWithin (N+1) f I x‖≤M := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hI ((hSmooth x hx).of_le (by simp)) hx]
    exact hBound x hx
  have hTaylor := taylor_mean_remainder_bound (f:=f) (n:=N) (C:=M) hSmoothOn ht hDerivWithin
  have h₀ : (0:ℝ)∈I := ⟨le_rfl,hr.le⟩
  have hPoly : taylorWithinEval f N I 0 t=paperFiniteOrdinaryTaylorPolynomialDot f N t := by
    rw [taylor_within_apply,paperFiniteOrdinaryTaylorPolynomialDot,Finset.sum_range]
    apply Finset.sum_congr rfl
    intro k _
    rw [iteratedDerivWithin_eq_iteratedDeriv hI ((hSmooth 0 h₀).of_le (by simp)) h₀,
      ordinaryTaylorCoeffDot,sub_zero,smul_smul,mul_comm]
  rw [hPoly,sub_zero] at hTaylor
  have hFac : (1:ℝ)≤(N.factorial:ℝ) := by exact_mod_cast (Nat.factorial_pos N)
  exact hTaylor.trans (div_le_self (mul_nonneg hM (pow_nonneg ht.1 _)) hFac)

/-- Reflection of the ordinary coefficient polynomial follows
from the actual iterated derivative rule; no formal reflection
of an unrelated coefficient array. -/
theorem paperFiniteTaylorPolynomial_reflect_dot (f : ℝ→E) (N : ℕ) (t : ℝ) :
    paperFiniteOrdinaryTaylorPolynomialDot (fun u => f (-u)) N (-t) =
      paperFiniteOrdinaryTaylorPolynomialDot f N t := by
  unfold paperFiniteOrdinaryTaylorPolynomialDot
  apply Finset.sum_congr rfl
  intro k _
  simp only [ordinaryTaylorCoeffDot,iteratedDeriv_comp_neg,neg_zero,smul_smul]
  have hp : (-t)^k.val * (-1:ℝ)^k.val=t^k.val := by
    rw [←mul_pow]
    simp
  congr 1
  calc
    _ = ((-t)^k.val * (-1:ℝ)^k.val)*(k.val.factorial:ℝ)⁻¹ := by ring
    _ = _ := by rw [hp]

/-- Two-sided actual finite Taylor remainder on |t|≤r. -/
theorem paperFiniteTaylorRemainder_abs_dot
    (f : ℝ→E) (N : ℕ) (r M : ℝ) (hr : 0<r) (hM : 0≤M)
    (hSmooth : ∀ t : ℝ, |t|≤r → ContDiffAt ℝ ∞ f t)
    (hBound : ∀ t : ℝ, |t|≤r → ‖iteratedDeriv (N+1) f t‖≤M)
    (t : ℝ) (ht : |t|≤r) :
    ‖f t-paperFiniteOrdinaryTaylorPolynomialDot f N t‖≤M*|t|^(N+1) := by
  by_cases ht₀ : 0≤t
  · rw [abs_of_nonneg ht₀] at ht ⊢
    exact paperFiniteTaylorRemainder_nonneg_dot f N r M hr hM
      (fun u hu => hSmooth u (by rw [abs_of_nonneg hu.1]; exact hu.2))
      (fun u hu => hBound u (by rw [abs_of_nonneg hu.1]; exact hu.2)) t ⟨ht₀,ht⟩
  · let g := fun u : ℝ => f (-u)
    have ht' : -t∈Icc (0:ℝ) r := by
      rw [abs_of_neg (lt_of_not_ge ht₀)] at ht
      exact ⟨neg_nonneg.mpr (le_of_not_ge ht₀),ht⟩
    have hG (u : ℝ) (hu : u∈Icc (0:ℝ) r) : ContDiffAt ℝ ∞ g u := by
      have he : |-u|≤r := by rw [abs_neg,abs_of_nonneg hu.1]; exact hu.2
      exact (hSmooth (-u) he).comp u contDiffAt_id.neg
    have hJ (u : ℝ) (hu : u∈Icc (0:ℝ) r) : ‖iteratedDeriv (N+1) g u‖≤M := by
      dsimp only [g]
      rw [iteratedDeriv_comp_neg,norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
      exact hBound (-u) (by rw [abs_neg,abs_of_nonneg hu.1]; exact hu.2)
    have h := paperFiniteTaylorRemainder_nonneg_dot g N r M hr hM hG hJ (-t) ht'
    dsimp only [g] at h
    rw [neg_neg,paperFiniteTaylorPolynomial_reflect_dot] at h
    rwa [abs_of_neg (lt_of_not_ge ht₀)]

/-- Each finite order gets one common actual Taylor remainder
constant, before the parameter p and sample point t. -/
theorem paperUniformFiniteTaylorRemainder_dot {P : Type*}
    (f : P→ℝ→E) (I : Set ℝ) (r : ℝ) (hr : 0<r)
    (hI : ∀ t : ℝ, |t|≤r → t∈I)
    (hf : ∀ p t, t∈I → ContDiffAt ℝ ∞ (f p) t)
    (hF : paperUniformDerivativeBoundDot f I) :
    ∀ N : ℕ, ∃ M : ℝ, 0≤M ∧ ∀ p t, |t|≤r →
      ‖f p t-paperFiniteOrdinaryTaylorPolynomialDot (f p) N t‖≤M*|t|^(N+1) := by
  intro N
  obtain ⟨M,hM,h⟩ := hF (N+1)
  exact ⟨M,hM,fun p t ht => paperFiniteTaylorRemainder_abs_dot (f p) N r M hr hM
    (fun u hu => hf p u (hI u hu)) (fun u hu => h p u (hI u hu)) t ht⟩

#print axioms paperFiniteTaylorRemainder_nonneg_dot
#print axioms paperFiniteTaylorPolynomial_reflect_dot
#print axioms paperFiniteTaylorRemainder_abs_dot
#print axioms paperUniformFiniteTaylorRemainder_dot
end Wigner.SupplementPV.AnalyticWordControlDot
