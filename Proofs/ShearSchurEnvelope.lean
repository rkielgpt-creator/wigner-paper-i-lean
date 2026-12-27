module
public import ShearSchurData

@[expose] public section

/-! # A separable Gaussian majorant for all finite tensor powers -/
noncomputable section
namespace Flandrin.ShearSchur
open MeasureTheory
open scoped ComplexConjugate

variable {K : ℝ → ℝ → ℂ} {L : ℝ} {d : ℕ}

def gaussian (d : ℕ) (δ : ℝ) (x : Xspace d) : ℝ := ∏ i, Real.exp (-δ * x i ^ 2)

theorem gaussian_memLp (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    MemLp (gaussian d δ) 2 volume := by
  have hc : Continuous (gaussian d δ) := by unfold gaussian;fun_prop
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  have he : (fun x => ‖gaussian d δ x‖^2) =
      (fun x : Xspace d => ∏ i, Real.exp (-(2*δ) * x i ^ 2)) := by
    funext x
    rw [gaussian,norm_prod,← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,sq,←Real.exp_add]
    congr 1
    ring
  rw [he]
  exact Integrable.fintype_prod (μ:=fun _ : Fin d => (volume : Measure ℝ))
    (f:=fun (_ : Fin d) (x : ℝ) => Real.exp (-(2*δ) * x^2))
    (fun _ => integrable_exp_neg_mul_sq (by positivity))

theorem Datum.tensor_cont (h : Datum K L) (d : ℕ) :
    Continuous (Function.uncurry (tensor d K)) := by
  unfold Function.uncurry tensor
  exact continuous_finsetProd _ fun i _ => h.cont.comp
    (show Continuous (fun p : Xspace d × Xspace d => (p.1 i,p.2 i)) by fun_prop)

theorem Datum.envelope (h : Datum K L) (d : ℕ) :
    ∃ g f : Xspace d → ℝ, MemLp g 2 volume ∧ MemLp f 2 volume ∧
      ∀ x y, ‖tensor d K x y‖ ≤ g x * f y := by
  obtain ⟨c,δ,_,hδ,hb⟩ := h.bound
  have hg := gaussian_memLp d hδ
  refine ⟨_,_,hg.const_mul (c^d),hg,?_⟩
  intro x y
  rw [tensor,norm_prod]
  apply (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => hb (x i) (y i))).trans_eq
  simp only [mul_add,Real.exp_add,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,gaussian,mul_assoc]

theorem Datum.column (h : Datum K L) (y : Xspace d) :
    MemLp (fun x => tensor d K x y) 2 volume := by
  obtain ⟨g,f,hg,_,hb⟩ := h.envelope d
  have hc : Continuous (fun x => tensor d K x y) :=
    (h.tensor_cont d).comp (show Continuous (fun x : Xspace d => (x,y)) by fun_prop)
  exact (hg.const_mul (f y)).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (hb x y).trans_eq (mul_comm _ _))

theorem Datum.joint (h : Datum K L) {F G : Xspace d → ℂ}
    (hf : MemLp F 2 volume) (hg : MemLp G 2 volume)
    (hF : Measurable F) (hG : Measurable G) :
    Integrable (fun p : Xspace d × Xspace d => conj (G p.1) * tensor d K p.1 p.2 * F p.2)
      (volume.prod volume) := by
  obtain ⟨g,f,hg',hf',hb⟩ := h.envelope d
  apply ((hg.norm.integrable_mul hg').mul_prod (hf'.integrable_mul hf.norm)).mono'
  · have ht := (h.tensor_cont d).measurable
    unfold Function.uncurry at ht
    exact (show Measurable (fun p : Xspace d × Xspace d =>
      conj (G p.1) * tensor d K p.1 p.2 * F p.2) by fun_prop).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun p => ?_
    simp only [Pi.mul_apply,norm_mul,Complex.norm_conj]
    calc
      _ ≤ ‖G p.1‖ * (g p.1 * f p.2) * ‖F p.2‖ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hb p.1 p.2) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring

theorem Datum.joint_integrable (h : Datum K L) (F G : PhysicalH d) :
    Integrable (fun p : Xspace d × Xspace d => conj (G p.1) * tensor d K p.1 p.2 * F p.2)
      volume := by
  rw [Measure.volume_eq_prod]
  exact h.joint (Lp.memLp F) (Lp.memLp G)
    (Lp.stronglyMeasurable F).measurable (Lp.stronglyMeasurable G).measurable

#print axioms Datum.joint_integrable
end Flandrin.ShearSchur
