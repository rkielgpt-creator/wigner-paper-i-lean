module
public import OpposingReciprocal
public import OpposingCutoffMultiplier

@[expose] public section

/-!
Paper I supplement, Lemma 6.2. The phase derivative is s times d.
A uniform lower bound on |d| and upper bounds on its first two
derivatives yield the (1 + |s| / p)⁻² decay used for the Gram kernel.
-/
noncomputable section
namespace Flandrin.OpposingByParts
open MeasureTheory Real Set
open Flandrin.OpposingCutoff
open scoped Interval ComplexConjugate

def oscCost (a b m D C : ℝ) : ℝ := 2 * (C*|b-a| + 6*(rcost m D)^2*C*|b-a|)

variable {a b m D C p s : ℝ} {θ d u v : ℝ → ℝ} {A A' A'' : ℝ → ℂ}

theorem oscCost_nonneg (a b m D : ℝ) (hC : 0 ≤ C) : 0 ≤ oscCost a b m D C := by
  unfold oscCost
  positivity

theorem nonstationary (hm : 0 < m) (hD : 0 ≤ D) (hC : 0 ≤ C) (hp : 1 ≤ p)
    (hθ : ∀ x ∈ [[a,b]], HasDerivAt θ (s*d x) x)
    (hd : ∀ x ∈ [[a,b]], HasDerivAt d (u x) x)
    (hu : ∀ x ∈ [[a,b]], HasDerivAt u (v x) x) (hv : ContinuousOn v [[a,b]])
    (hdb : ∀ x ∈ [[a,b]], m ≤ |d x| ∧ |u x| ≤ D ∧ |v x| ≤ D)
    (hA : ∀ x ∈ [[a,b]], HasDerivAt A (A' x) x)
    (hA' : ∀ x ∈ [[a,b]], HasDerivAt A' (A'' x) x) (hA'' : ContinuousOn A'' [[a,b]])
    (ha : A a = 0) (hb : A b = 0) (ha' : A' a = 0) (hb' : A' b = 0)
    (hAb : ∀ x ∈ [[a,b]], ‖A x‖ ≤ C ∧ ‖A' x‖ ≤ C*p ∧ ‖A'' x‖ ≤ C*p^2) :
    ‖∫ x in a..b, A x * wave (θ x)‖ ≤ oscCost a b m D C / (1+|s|/p)^2 := by
  let z : ℂ := s * Complex.I
  let E' (x : ℝ) := wave (θ x) * (↑(s*d x) * Complex.I)
  have hn (x : ℝ) (hx : x ∈ [[a,b]]) : d x ≠ 0 := abs_pos.mp (hm.trans_le (hdb x hx).1)
  have cθ : ContinuousOn θ [[a,b]] := fun x hx => (hθ x hx).continuousAt.continuousWithinAt
  have cd : ContinuousOn d [[a,b]] := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have cu : ContinuousOn u [[a,b]] := fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have hE (x : ℝ) (hx : x ∈ [[a,b]]) :
      HasDerivAt (fun y => wave (θ y)) (E' x) x :=
    ((hθ x hx).ofReal_comp.mul_const Complex.I).cexp
  have hi : ContinuousOn E' [[a,b]] :=
    (wave_continuous.comp_continuousOn cθ).mul
      ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul cd)).mul
        continuousOn_const)
  have hz : |s| = ‖z‖ := by simp [z,Complex.norm_real,Real.norm_eq_abs]
  rw [hz]
  refine decay (r := fun x => ((d x)⁻¹ : ℝ)) (r' := fun x => (reciprocalD d u x : ℂ))
    (r'' := fun x => (reciprocalDD d u v x : ℂ))
    (rcost_nonneg hm hD) hC hp hE hi.intervalIntegrable (fun _ _ => norm_wave _)
    ?_ ?_ ?_ ?_ hA hA' hA'' ha hb ha' hb' ?_ hAb
  · intro x hx
    have h := Complex.ofReal_ne_zero.mpr (hn x hx)
    simp only [E',z,Complex.ofReal_inv,Complex.ofReal_mul]
    field_simp
  · exact fun x hx => (reciprocal_deriv (hd x hx) (hn x hx)).ofReal_comp
  · exact fun x hx => (reciprocal_deriv' (hd x hx) (hu x hx) (hn x hx)).ofReal_comp
  · exact Complex.continuous_ofReal.comp_continuousOn (reciprocal_continuous cd cu hv hn)
  · intro x hx
    simp only [Complex.norm_real,Real.norm_eq_abs]
    obtain ⟨h₁,h₂,h₃⟩ := hdb x hx
    exact reciprocal_bound hm hD h₁ h₂ h₃

#print axioms nonstationary
end Flandrin.OpposingByParts
