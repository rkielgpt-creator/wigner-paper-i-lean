module
public import ShearVacuumSlice
@[expose] public section
noncomputable section
namespace Flandrin.ShearVacuum
open Complex MeasureTheory Shear ShearSchur
open scoped Real ComplexConjugate ComplexInnerProductSpace
variable {b : ℝ} {s : ℂ} {d : ℕ}

theorem reflect_jacobian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : Xspace d) (h : Xspace d → E) :
    (∫ q, h (reflectAt q y)) = ((2:ℝ)^d)⁻¹ • ∫ x, h x := by
  rw [show (fun q => h (reflectAt q y)) = (fun q => (fun x => h (x-y)) ((2:ℝ) • q)) from rfl]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun x => h (x-y)) 2,
    integral_sub_right_eq_self,Module.finrank_pi,Fintype.card_fin]
  norm_num

theorem reflect_fubini (H : Xspace d → Xspace d → ℂ) (hm : Measurable (Function.uncurry H))
    (hi : Integrable (Function.uncurry H) (volume.prod volume)) :
    (2:ℂ)^d * (∫ q, ∫ y, H (reflectAt q y) y) = ∫ x, ∫ y, H x y := by
  let G (q y : Xspace d) := H (reflectAt q y) y
  have hg : Measurable (Function.uncurry G) :=
    hm.comp (by unfold reflectAt; fun_prop : Measurable
      (fun z : Xspace d × Xspace d => (reflectAt z.1 z.2,z.2)))
  have hG : Integrable (Function.uncurry G) (volume.prod volume) := by
    apply (integrable_prod_iff' hg.aestronglyMeasurable).mpr
    obtain ⟨hl,hr⟩ := (integrable_prod_iff' hi.aestronglyMeasurable).mp hi
    constructor
    · filter_upwards [hl] with y hy
      exact ((measurePreserving_sub_right volume y).integrable_comp_of_integrable hy).comp_smul
        (by norm_num : (2:ℝ) ≠ 0)
    · apply (hr.const_mul ((2:ℝ)^d)⁻¹).congr
      exact ae_of_all _ fun y => (reflect_jacobian y (fun x => ‖H x y‖)).symm
  rw [integral_integral_swap hG,integral_integral_swap hi,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [reflect_jacobian y (fun x => H x y),Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_pow,Complex.ofReal_ofNat,mul_inv_cancel_left₀ (by norm_num : (2:ℂ)^d ≠ 0)]

#print axioms reflect_fubini
end Flandrin.ShearVacuum
