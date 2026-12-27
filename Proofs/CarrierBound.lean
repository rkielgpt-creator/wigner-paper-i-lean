module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the corrected
Cauchy-Schwarz estimate in the continuous graph note (7f53ff94 §3) and
its restricted version for proper domains (a143b845 §§2-3).
The arguments of B are ordered as in W(u,v), linear in u.
-/
noncomputable section
open scoped ComplexConjugate
namespace Wigner.NegativeCorrection
variable {E : Type*} [AddCommGroup E] [Module ℂ E]
variable {P : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ} {k : ℕ}

lemma form_cauchy (hs : ∀ u v, P v u = conj (P u v)) (hp : ∀ u, 0 ≤ (P u u).re)
    (u v : E) : ‖P u v‖ ^ 2 ≤ (P u u).re * (P v v).re := by
  let core : PreInnerProductSpace.Core ℂ E :=
    { inner := fun x y => P y x
      conj_inner_symm := fun x y => (hs x y).symm
      re_inner_nonneg := hp
      add_left := fun x y z => map_add (P z) x y
      smul_left := fun x y r => map_smulₛₗ (P y) r x }
  have h : ‖P v u‖ * ‖P u v‖ ≤ (P u u).re * (P v v).re :=
    InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℂ) u v
  simpa only [hs u v, Complex.norm_conj, sq] using h

lemma correction_norm {p q : Fin k → ℂ} {U V : ℝ}
    (hu : ∀ i, ‖p i‖ ≤ U) (hv : ∀ i, ‖q i‖ ≤ V) :
    ‖∑ i, p i * conj (q i)‖ ≤ k * (U * V) := by
  apply (norm_sum_le _ _).trans
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => show
      ‖p i * conj (q i)‖ ≤ U * V by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hu i) (hv i) (norm_nonneg _) ((norm_nonneg _).trans (hu i)))
  simpa using h

/-- The small factor for the high probe also controls the cross term. -/
theorem paid_cross {B : E → E → ℂ} {c : E → Fin k → ℂ}
    (hs : ∀ u v, P v u = conj (P u v)) (hp : ∀ u, 0 ≤ (P u u).re)
    (he : ∀ u v, P u v = B u v + ∑ i, c u i * conj (c v i))
    {u v : E} {A D δ : ℝ} (hδ : 0 ≤ δ) (hA : 0 ≤ A)
    (hu : (B u u).re ≤ A * δ^2) (hv : (B v v).re ≤ A)
    (cu : ∀ i, ‖c u i‖ ≤ D * δ) (cv : ∀ i, ‖c v i‖ ≤ D) :
    ‖B u v‖ ≤ (A + 2 * k * D^2) * δ := by
  have diag (x : E) (a : ℝ) (h : ∀ i, ‖c x i‖ ≤ a) :
      (P x x).re ≤ (B x x).re + k * (a*a) := by
    rw [he, Complex.add_re]
    exact add_le_add_right ((Complex.re_le_norm _).trans (correction_norm h h)) _
  have h₁ : (P u u).re ≤ (A + k * D^2) * δ^2 := by
    apply (diag _ _ cu).trans
    linarith
  have h₂ : (P v v).re ≤ A + k * D^2 := by
    apply (diag _ _ cv).trans
    linarith
  have hh : ‖P u v‖ ≤ (A + k * D^2) * δ := by
    have h := (form_cauchy hs hp u v).trans
      (mul_le_mul h₁ h₂ (hp _) ((hp _).trans h₁))
    exact le_of_sq_le_sq (by linarith) (mul_nonneg
      (add_nonneg hA (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))) hδ)
  rw [← add_sub_cancel_right (B u v) (∑ i, c u i * conj (c v i)), ← he]
  apply (norm_sub_le _ _).trans
  apply (add_le_add hh (correction_norm cu cv)).trans
  exact le_of_eq (by ring)

#print axioms paid_cross
end Wigner.NegativeCorrection
