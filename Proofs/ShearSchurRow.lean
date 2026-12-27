module
public import ShearSchurTensor

@[expose] public section

/-! # The integrable majorant in the weighted Schur test -/
noncomputable section
namespace Flandrin.ShearSchur
open MeasureTheory
open scoped ComplexConjugate ComplexInnerProductSpace

variable {K : ℝ → ℝ → ℂ} {L : ℝ} {d : ℕ} {w : Xspace d → ℝ}

theorem physical_sq (F : PhysicalH d) : (∫ y, ‖F y‖^2) = ‖F‖^2 := by
  have he := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) F
  change ⟪F,F⟫ = (‖F‖ : ℂ)^2 at he
  rw [L2.inner_def] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,←he,←integral_complex_ofReal]
  simp only [RCLike.inner_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq]

def row (K : ℝ → ℝ → ℂ) (w : Xspace d → ℝ) (F : PhysicalH d)
    (p : Xspace d × Xspace d) : ℝ :=
  (‖gram d K p.1 p.2‖ * w p.2) * (‖F p.1‖^2 / w p.1)

theorem Weighted.row_nonneg (hw : Weighted K L w) (F : PhysicalH d)
    (p : Xspace d × Xspace d) : 0 ≤ row K w F p := by
  unfold row
  have := hw.pos p.1
  have := hw.pos p.2
  positivity

theorem Weighted.row_integral (hw : Weighted K L w) (F : PhysicalH d) (y : Xspace d) :
    (∫ z, row K w F (y,z)) = L^d * ‖F y‖^2 := by
  simp only [row,integral_mul_const,hw.value]
  have := hw.pos y
  field_simp

theorem Weighted.row_integrable (hw : Weighted K L w) (h : Datum K L) (F : PhysicalH d) :
    Integrable (row K w F) (volume.prod volume) := by
  have hm : Measurable (row K w F) := by
    have hg := h.gram_measurable d
    unfold Function.uncurry at hg
    have hF := (Lp.stronglyMeasurable F).measurable
    have hw' := hw.cont.measurable
    unfold row
    fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall fun y => (hw.int y).mul_const (‖F y‖^2 / w y),?_⟩
  simp_rw [Real.norm_of_nonneg (hw.row_nonneg F _),hw.row_integral]
  exact (Lp.memLp F).norm.integrable_sq.const_mul _

theorem Weighted.row_total (hw : Weighted K L w) (h : Datum K L) (F : PhysicalH d) :
    (∫ p, row K w F p ∂volume.prod volume) = L^d * ‖F‖^2 := by
  rw [integral_prod _ (hw.row_integrable h F)]
  simp_rw [hw.row_integral,integral_const_mul,physical_sq]

theorem weighted_amgm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    x*y ≤ (b*(x^2/a) + a*(y^2/b))/2 := by
  field_simp
  linarith only [sq_nonneg (b*x-a*y)]

theorem Weighted.pointwise (hw : Weighted K L w) (F : PhysicalH d) (y z : Xspace d) :
    ‖conj (F y) * (gram d K y z * F z)‖ ≤ (row K w F (y,z) + row K w F (z,y))/2 := by
  simp only [norm_mul,Complex.norm_conj,row]
  rw [gram_swap K y z,Complex.norm_conj]
  have h := mul_le_mul_of_nonneg_left
    (weighted_amgm (hw.pos y) (hw.pos z) ‖F y‖ ‖F z‖) (norm_nonneg (gram d K y z))
  linarith only [h]

#print axioms Weighted.row_total
end Flandrin.ShearSchur
