module
public import ShearSchurEnvelope

@[expose] public section

/-! # The kernel action and its Gram form -/
noncomputable section
namespace Flandrin.ShearSchur
open MeasureTheory
open scoped ComplexConjugate ComplexInnerProductSpace

variable {K : ℝ → ℝ → ℂ} {L : ℝ} {d : ℕ}

def output (K : ℝ → ℝ → ℂ) (F : PhysicalH d) (x : Xspace d) : ℂ :=
  ∫ y, tensor d K x y * F y

def gram (d : ℕ) (K : ℝ → ℝ → ℂ) (y z : Xspace d) : ℂ :=
  ∫ x, conj (tensor d K x y) * tensor d K x z

theorem Datum.output_memLp (h : Datum K L) (F : PhysicalH d) : MemLp (output K F) 2 volume := by
  have hm : StronglyMeasurable (output K F) :=
    StronglyMeasurable.integral_prod_right (f := fun x y => tensor d K x y * F y)
      ((h.tensor_cont d).stronglyMeasurable.mul
        ((Lp.stronglyMeasurable F).comp_measurable measurable_snd))
  obtain ⟨g,f,hg,hf,hb⟩ := h.envelope d
  have hi : Integrable (fun y => f y * ‖F y‖) volume := hf.integrable_mul (Lp.memLp F).norm
  refine (hg.const_mul (∫ y, f y * ‖F y‖)).mono' hm.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [mul_comm,←integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.const_mul (g x))
  refine Filter.Eventually.of_forall fun y => ?_
  rw [norm_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb x y) (norm_nonneg _)

def Datum.action (h : Datum K L) (F : PhysicalH d) : PhysicalH d :=
  (h.output_memLp F).toLp _

theorem Datum.action_ae (h : Datum K L) (F : PhysicalH d) :
    ⇑(h.action F) =ᵐ[volume] output K F := (h.output_memLp F).coeFn_toLp

theorem Datum.action_inner (h : Datum K L) (F G : PhysicalH d) :
    ⟪G,h.action F⟫ = ∫ x, ∫ y, conj (G x) * tensor d K x y * F y := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.action_ae F] with x hx
  simp_rw [RCLike.inner_apply,hx,output,mul_assoc,integral_const_mul]
  exact mul_comm _ _

theorem Datum.column_pairing (h : Datum K L) (F : PhysicalH d) (y : Xspace d) :
    (∫ x, conj (tensor d K x y) * h.action F x) = ∫ z, gram d K y z * F z := by
  have hc : Continuous (fun x => tensor d K x y) :=
    (h.tensor_cont d).comp (show Continuous (fun x : Xspace d => (x,y)) by fun_prop)
  have hi := h.joint (Lp.memLp F) (h.column y) (Lp.stronglyMeasurable F).measurable hc.measurable
  calc
    _ = ∫ x, ∫ z, conj (tensor d K x y) * tensor d K x z * F z := by
      apply integral_congr_ae
      filter_upwards [h.action_ae F] with x hx
      simp_rw [hx,output,mul_assoc,integral_const_mul]
    _ = _ := by
      rw [integral_integral_swap hi]
      simp_rw [integral_mul_const,gram]

theorem Datum.action_sq (h : Datum K L) (F : PhysicalH d) :
    (↑(‖h.action F‖^2) : ℂ) =
      ∫ y, ∫ z, conj (F y) * (gram d K y z * F z) := by
  have hi := h.joint (Lp.memLp F) (Lp.memLp (h.action F))
    (Lp.stronglyMeasurable F).measurable (Lp.stronglyMeasurable (h.action F)).measurable
  have he := h.action_inner F (h.action F)
  rw [inner_self_eq_norm_sq_to_K,integral_integral_swap hi] at he
  have he' := congrArg conj he
  change conj ((‖h.action F‖ : ℂ)^2) = _ at he'
  rw [map_pow,Complex.conj_ofReal,←integral_conj] at he'
  rw [Complex.ofReal_pow,he']
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  dsimp only
  rw [←integral_conj,integral_const_mul,←h.column_pairing]
  simp_rw [map_mul,starRingEnd_self_apply,integral_mul_const]
  rw [mul_comm]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

#print axioms Datum.action_sq
end Flandrin.ShearSchur
