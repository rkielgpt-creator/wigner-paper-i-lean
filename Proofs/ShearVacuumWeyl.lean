module
public import ShearVacuumSymbol
public import FiniteWeyl
@[expose] public section

/-! Weyl localization with a complex integrable symbol. We use the
adjoint of the Riesz operator to place the symbol in the second slot
of the Mathlib inner product. -/
noncomputable section
namespace Flandrin.ShearVacuum
open MeasureTheory Complex
open scoped ComplexInnerProductSpace
variable {d : ℕ} {a : PhaseX d → ℂ}

theorem weighted_L1 (ha : Integrable a (phaseVolume d)) (f g : PhysicalH d) :
    Integrable (fun x => a x * wignerPhase f g x) (phaseVolume d) := by
  apply (ha.norm.mul_const (Real.pi⁻¹^d * (‖g‖ * ‖f‖))).mono'
    (ha.aestronglyMeasurable.mul (wignerPhase_meas f g).aestronglyMeasurable)
  refine ae_of_all _ fun x => ?_
  change ‖a x * wignerPhase f g x‖ ≤ ‖a x‖ * (Real.pi⁻¹^d * (‖g‖ * ‖f‖))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (wigner_cross_bound f g (qCoord x) (pCoord x)) (norm_nonneg _)

theorem weighted_weyl (ha : Integrable a (phaseVolume d)) :
    ∃! A : PhysicalH d →L[ℂ] PhysicalH d, ∀ f g,
      (∫ x, a x * wignerPhase f g x ∂phaseVolume d) = ⟪g,A f⟫ := by
  let W (g f : PhysicalH d) := ∫ x, a x * wignerPhase f g x ∂phaseVolume d
  let B : PhysicalH d →ₗ⋆[ℂ] PhysicalH d →ₗ[ℂ] ℂ := by
    refine LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) W ?_ ?_ ?_ ?_
    · intro g h f
      unfold W
      rw [← integral_add (weighted_L1 ha f g) (weighted_L1 ha f h)]
      simp only [literalHilbert,map_add,inner_add_left,mul_add]
    · intro c g f
      unfold W
      rw [smul_eq_mul,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [literalHilbert,map_smul,inner_smul_left]
      ring
    · intro g f h
      unfold W
      rw [← integral_add (weighted_L1 ha f g) (weighted_L1 ha h g)]
      simp only [literalHilbert,inner_add_right,mul_add]
    · intro c g f
      unfold W
      rw [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [literalHilbert,inner_smul_right]
      ring
  let D := (∫ x, ‖a x‖ ∂phaseVolume d) * Real.pi⁻¹^d
  have hb (g f : PhysicalH d) : ‖B g f‖ ≤ D * ‖g‖ * ‖f‖ := by
    change ‖W g f‖ ≤ _
    apply (norm_integral_le_integral_norm _).trans
    calc
      _ ≤ ∫ x, ‖a x‖ * (Real.pi⁻¹^d * (‖g‖ * ‖f‖)) ∂phaseVolume d := by
        apply integral_mono (weighted_L1 ha f g).norm (ha.norm.mul_const _)
        intro x
        simp only [norm_mul]
        exact mul_le_mul_of_nonneg_left (wigner_cross_bound f g (qCoord x) (pCoord x)) (norm_nonneg _)
      _ = _ := by rw [integral_mul_const]; unfold D; ring
  let C := B.mkContinuous₂ D hb
  let L := InnerProductSpace.continuousLinearMapOfBilin C
  refine ⟨L.adjoint,?_,?_⟩
  · intro f g
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (InnerProductSpace.continuousLinearMapOfBilin_apply C g f).symm
  · intro A hA
    apply ContinuousLinearMap.ext
    intro f
    apply ext_inner_left ℂ
    intro g
    rw [← hA,ContinuousLinearMap.adjoint_inner_right]
    exact (InnerProductSpace.continuousLinearMapOfBilin_apply C g f).symm

#print axioms weighted_weyl
end Flandrin.ShearVacuum
