module
public import ShearSchurWitness

@[expose] public section

/-! # Exact norm of a physical integral operator with a Gaussian Gram kernel -/
noncomputable section
namespace Flandrin.ShearSchur
open MeasureTheory
open scoped ComplexConjugate ComplexInnerProductSpace

variable {K : ℝ → ℝ → ℂ} {L B : ℝ} {d : ℕ}

theorem Datum.opNorm (h : Datum K L) (A : PhysicalH d →L[ℂ] PhysicalH d)
    (hA : ∀ F G : PhysicalH d, ⟪G, A F⟫ =
      ∫ x, ∫ y, conj (G x) * tensor d K x y * F y) :
    ‖A‖ = L ^ ((d:ℝ)/2) := by
  have ha (F : PhysicalH d) : A F = h.action F :=
    ext_inner_left ℂ (fun G => (hA F G).trans (h.action_inner F G).symm)
  apply le_antisymm
  · apply A.opNorm_le_bound (Real.rpow_pos_of_pos h.pos _).le
    intro F
    rw [ha]
    exact h.action_bound F
  · obtain ⟨F,hF,he⟩ := h.attained d
    have hb := A.le_opNorm F
    rw [ha,he] at hb
    exact le_of_mul_le_mul_right hb (norm_pos_iff.mpr hF)

theorem Datum.opNorm_inv (h : Datum K B⁻¹) (A : PhysicalH d →L[ℂ] PhysicalH d)
    (hA : ∀ F G : PhysicalH d, ⟪G, A F⟫ =
      ∫ x, ∫ y, conj (G x) * tensor d K x y * F y) :
    ‖A‖ = B ^ (-(d:ℝ)/2) := by
  have hb : 0 < B := inv_pos.mp h.pos
  rw [h.opNorm A hA,Real.inv_rpow hb.le,neg_div,Real.rpow_neg hb.le]

#print axioms Datum.opNorm
#print axioms Datum.opNorm_inv
end Flandrin.ShearSchur
