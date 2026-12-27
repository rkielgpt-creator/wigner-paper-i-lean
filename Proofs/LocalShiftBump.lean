module
public import WignerSupplementVdCJoinDot
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section

/-! The actual twice-shifted complex amplitude has a uniform first
derivative bound and remains supported in the original window. -/

noncomputable section
namespace Wigner.SupplementPV
open Set MeasureTheory
open scoped InnerProductSpace Interval ComplexConjugate

structure LocalBump (ψ : ℝ → ℂ) (P : ℝ) : Prop where
  support : ∀ t ∉ Icc (-2:ℝ) 2, ψ t = 0
  bound : ∀ t, ‖ψ t‖ ≤ P
  smooth : ∃ dψ : ℝ → ℂ, (∀ t, HasDerivAt ψ (dψ t) t) ∧ Continuous dψ ∧
    ∀ t, ‖dψ t‖ ≤ P

variable {ψ : ℝ → ℂ} {P : ℝ}

theorem LocalBump.nonneg (h : LocalBump ψ P) : 0 ≤ P :=
  (norm_nonneg _).trans (h.bound 0)

theorem LocalBump.cont (h : LocalBump ψ P) : Continuous ψ := by
  obtain ⟨d,hd,_⟩ := h.smooth
  exact continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt

theorem LocalBump.shift (h : LocalBump ψ P) (r : ℝ) :
    LocalBump (shiftWeightDot ψ r) (2*P^2) := by
  have hc := h.cont
  obtain ⟨d,hd,hdc,hdb⟩ := h.smooth
  refine ⟨shiftWeight_support_dot ψ h.support r,?_,fun t =>
    star (d t) * ψ (t+r) + star (ψ t) * d (t+r),?_,?_,?_⟩
  · intro t
    rw [shiftWeightDot,norm_mul,Complex.norm_conj]
    exact (mul_le_mul (h.bound t) (h.bound (t+r)) (norm_nonneg _) h.nonneg).trans
      (by nlinarith [sq_nonneg P])
  · intro t
    exact (hd t).star.mul ((hd (t+r)).comp_add_const t r)
  · fun_prop
  · intro t
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,norm_star]
    exact (add_le_add (mul_le_mul (hdb t) (h.bound (t+r)) (norm_nonneg _) h.nonneg)
      (mul_le_mul (h.bound t) (hdb (t+r)) (norm_nonneg _) h.nonneg)).trans_eq (by ring)

theorem LocalBump.double (h : LocalBump ψ P) (r s : ℝ) :
    LocalBump (shiftWeightDot (shiftWeightDot ψ r) s) (8*P^4) := by
  simpa only [show 2*(2*P^2)^2 = 8*P^4 by ring] using (h.shift r).shift s

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem LocalBump.coeff_window (h : LocalBump ψ P) (v : H) (u : ℝ → H) :
    (∫ t, ψ t * ⟪v,u t⟫_ℂ) = ∫ t in (-4:ℝ)..4, ψ t * ⟪v,u t⟫_ℂ := by
  rw [intervalIntegral.integral_of_le (by norm_num),← integral_Icc_eq_integral_Ioc]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have h₂ : t ∉ Icc (-2:ℝ) 2 := fun h' =>
    ht ⟨by linarith [h'.1],by linarith [h'.2]⟩
  rw [h.support t h₂,zero_mul]

#print axioms LocalBump.double
#print axioms LocalBump.coeff_window
end Wigner.SupplementPV
