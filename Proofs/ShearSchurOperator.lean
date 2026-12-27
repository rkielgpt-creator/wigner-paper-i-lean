module
public import ShearSchurNorm

@[expose] public section

/-! # Construction of the bounded integral operator -/
noncomputable section
namespace Flandrin.ShearSchur
open MeasureTheory
open scoped ComplexConjugate ComplexInnerProductSpace

variable {K : ℝ → ℝ → ℂ} {L : ℝ} {d : ℕ}

theorem Datum.output_integrable (h : Datum K L) (F : PhysicalH d) (x : Xspace d) :
    Integrable (fun y => tensor d K x y * F y) volume := by
  obtain ⟨g,f,_,hf,hb⟩ := h.envelope d
  have hc : Continuous (tensor d K x) :=
    (h.tensor_cont d).comp (show Continuous (fun y : Xspace d => (x,y)) by fun_prop)
  have hr : MemLp (tensor d K x) 2 volume :=
    (hf.const_mul (g x)).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall (hb x))
  exact hr.integrable_mul (Lp.memLp F)

theorem Datum.action_add (h : Datum K L) (F G : PhysicalH d) :
    h.action (F+G) = h.action F + h.action G := by
  apply Lp.ext
  filter_upwards [h.action_ae (F+G),Lp.coeFn_add (h.action F) (h.action G),
    h.action_ae F,h.action_ae G] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,Pi.add_apply,h₃,h₄,output,output,output,
    ←integral_add (h.output_integrable F x) (h.output_integrable G x)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add F G] with y hy
  rw [hy,Pi.add_apply,mul_add]

theorem Datum.action_smul (h : Datum K L) (c : ℂ) (F : PhysicalH d) :
    h.action (c • F) = c • h.action F := by
  apply Lp.ext
  filter_upwards [h.action_ae (c • F),Lp.coeFn_smul c (h.action F),
    h.action_ae F] with x h₁ h₂ h₃
  rw [h₁,h₂,Pi.smul_apply,h₃,output,output,←integral_smul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c F] with y hy
  rw [hy,Pi.smul_apply,mul_smul_comm]

def Datum.operator (h : Datum K L) (d : ℕ) : PhysicalH d →L[ℂ] PhysicalH d :=
  LinearMap.mkContinuous
    (⟨⟨h.action,h.action_add⟩,h.action_smul⟩ : PhysicalH d →ₗ[ℂ] PhysicalH d)
    (L ^ ((d:ℝ)/2)) h.action_bound

theorem Datum.operator_inner (h : Datum K L) (F G : PhysicalH d) :
    ⟪G,h.operator d F⟫ = ∫ x, ∫ y, conj (G x) * tensor d K x y * F y :=
  h.action_inner F G

theorem Datum.operator_norm (h : Datum K L) (d : ℕ) :
    ‖h.operator d‖ = L ^ ((d:ℝ)/2) := h.opNorm _ h.operator_inner

#print axioms Datum.operator_norm
end Flandrin.ShearSchur
