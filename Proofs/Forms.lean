module
public import Weyl
public import PhaseMeas

@[expose] public section
namespace Flandrin
open MeasureTheory Complex Filter Set
open scoped ComplexConjugate ComplexInnerProductSpace BigOperators
noncomputable section
theorem literalHilbert {d:ℕ} (F G:PhysicalH d) (x:PhaseX d) :
  wignerPhase F G x=((Real.pi:ℂ)⁻¹)^d * ⟪phaseReflect (qCoord x) (pCoord x) G,F⟫ :=
    wigner_hilbert F G F G EventuallyEq.rfl EventuallyEq.rfl _ _
variable {d:ℕ} (μ:Measure (PhaseX d)) [IsFiniteMeasure μ]
def physicalForm (F G:PhysicalH d) := ∫x,wignerPhase F G x ∂μ
theorem phase_L1 (F G:PhysicalH d) : Integrable (wignerPhase F G) μ :=
  (integrable_const (Real.pi⁻¹^d*(‖G‖*‖F‖))).mono' (wignerPhase_meas F G).aestronglyMeasurable
    (Eventually.of_forall fun x=>wigner_cross_bound F G (qCoord x) (pCoord x))
theorem physicalForm_bound (F G:PhysicalH d) :
    ‖physicalForm μ F G‖≤(μ.real univ*Real.pi⁻¹^d)*‖G‖*‖F‖ := by
  exact (norm_integral_le_of_norm_le_const (μ:=μ) (f:=wignerPhase F G) (Eventually.of_forall fun x=>
    wigner_cross_bound F G (qCoord x) (pCoord x))).trans_eq (by ring)
theorem form_addL (F J G:PhysicalH d) :
    physicalForm μ (F+J) G=physicalForm μ F G+physicalForm μ J G := by
  unfold physicalForm; rw [←integral_add (phase_L1 μ F G) (phase_L1 μ J G)]
  apply integral_congr_ae; apply Eventually.of_forall; intro x
  simp only [literalHilbert,inner_add_right,mul_add]
theorem form_addR (F G J:PhysicalH d) :
    physicalForm μ F (G+J)=physicalForm μ F G+physicalForm μ F J := by
  unfold physicalForm; rw [←integral_add (phase_L1 μ F G) (phase_L1 μ F J)]
  apply integral_congr_ae; apply Eventually.of_forall; intro x
  simp only [literalHilbert,map_add,inner_add_left,mul_add]
theorem form_smulL (c:ℂ) (F G:PhysicalH d) :
    physicalForm μ (c•F) G=c*physicalForm μ F G := by
  unfold physicalForm; rw [←integral_const_mul]
  apply integral_congr_ae; apply Eventually.of_forall; intro x
  simp only [literalHilbert,inner_smul_right]; ring
theorem form_smulR (c:ℂ) (F G:PhysicalH d) :
    physicalForm μ F (c•G)=conj c*physicalForm μ F G := by
  unfold physicalForm; rw [←integral_const_mul]
  apply integral_congr_ae; apply Eventually.of_forall; intro x
  simp only [literalHilbert,map_smul,inner_smul_left]; ring
def formL (G:PhysicalH d) : PhysicalH d→L[ℂ]ℂ :=
  LinearMap.mkContinuous
    (⟨⟨fun F=>physicalForm μ F G,fun F J=>form_addL μ F J G⟩,fun c F=>form_smulL μ c F G⟩ : PhysicalH d→ₗ[ℂ]ℂ)
    ((μ.real univ*Real.pi⁻¹^d)*‖G‖) (fun F=>physicalForm_bound μ F G)
def formR (F:PhysicalH d) : PhysicalH d→L⋆[ℂ]ℂ :=
  LinearMap.mkContinuous
    (⟨⟨fun G=>physicalForm μ F G,fun G J=>form_addR μ F G J⟩,fun c G=>form_smulR μ c F G⟩ : PhysicalH d→ₗ⋆[ℂ]ℂ)
    ((μ.real univ*Real.pi⁻¹^d)*‖F‖) (fun G=>(physicalForm_bound μ F G).trans_eq (by ring))
theorem packet_span_dense (d:ℕ) : Dense (Submodule.span ℂ (range (@packetLp d)):Set (PhysicalH d)) := by
  rw [←Finsupp.range_linearCombination]; exact packetLp_dense d
/-- Equality on physical coherent pairs uniquely identifies the real Wigner
cutoff form on every L² input, not merely in a discrete spectral model. -/
theorem actualForm_extension (A:PhysicalH d→L[ℂ]PhysicalH d)
    (h:∀z w,physicalForm μ (packetLp z) (packetLp w)=⟪packetLp w,A (packetLp z)⟫) :
    ∀F G, physicalForm μ F G=⟪G,A F⟫ := by
  have h1 (w:Fin d→ℂ) : formL μ (packetLp w)=(innerSL ℂ (packetLp w)).comp A := by
    apply ContinuousLinearMap.ext_on (packet_span_dense d)
    rintro _ ⟨z,rfl⟩; exact h z w
  intro F G
  have h2 : formR μ F=innerSLFlip ℂ (A F) := by
    apply ContinuousLinearMap.ext_on (packet_span_dense d)
    rintro _ ⟨w,rfl⟩; exact DFunLike.congr_fun (h1 w) F
  exact DFunLike.congr_fun h2 G
#print axioms actualForm_extension
end
end Flandrin
