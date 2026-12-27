module
public import NegativeCorrection
public import CarrierBound

@[expose] public section

/-!
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the Tool Chest
continuous graph (7f53ff94 §§2-3) and proper domain (a143b845 §§2-3) proofs.
The latter uses the restricted space. The estimates isolate the algebra
from the construction and analytic estimates of the Gaussian probes.
-/
open scoped ComplexConjugate
noncomputable section
namespace Wigner.NegativeCorrection
variable {E : Type*} [AddCommGroup E] [Module ℂ E] {k : ℕ}
variable {B : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ} {e : Fin k → E}

theorem IndexLE.cross (hk : IndexLE B k) (hB : ∀ u v, B v u = conj (B u v))
    (he : ∀ i j, B (e i) (e j) = if i = j then -1 else 0)
    {u v : E} {A D δ : ℝ} (hδ : 0 ≤ δ) (hA : 0 ≤ A)
    (hu : (B u u).re ≤ A * δ^2) (hv : (B v v).re ≤ A)
    (cu : ∀ i, ‖B u (e i)‖ ≤ D * δ) (cv : ∀ i, ‖B v (e i)‖ ≤ D) :
    ‖B u v‖ ≤ (A + 2 * k * D^2) * δ :=
  paid_cross (B := fun x y => B x y) (c := fun x i => B x (e i))
    (corrected_hermitian hB e) (corrected_nonneg hB hk he) (corrected_apply B e)
    hδ hA hu hv cu cv

/-- Only the restricted probes require the corrected form. -/
theorem IndexLE.truncated_cross (hk : IndexLE B k) (hB : ∀ u v, B v u = conj (B u v))
    (he : ∀ i j, B (e i) (e j) = if i = j then -1 else 0)
    {u v : E} {A D δ : ℝ} (hδ : 0 ≤ δ) (hA : 0 ≤ A)
    (hu : (B u u).re ≤ A * δ^2) (hv : (B v v).re ≤ A)
    (cu : ∀ i, ‖B u (e i)‖ ≤ D * δ) (cv : ∀ i, ‖B v (e i)‖ ≤ D)
    {z : ℂ} {ε : ℝ} (herr : ‖z - B u v‖ ≤ ε ∨ ‖z - B v u‖ ≤ ε) :
    ‖z‖ ≤ ε + (A + 2 * k * D^2) * δ := by
  have h := hk.cross hB he hδ hA hu hv cu cv
  rcases herr with h₁ | h₂
  · exact (norm_le_norm_sub_add z (B u v)).trans (add_le_add h₁ h)
  · rw [← Complex.norm_conj (B u v), ← hB u v] at h
    exact (norm_le_norm_sub_add z (B v u)).trans (add_le_add h₂ h)

#print axioms IndexLE.cross
#print axioms IndexLE.truncated_cross
end Wigner.NegativeCorrection
