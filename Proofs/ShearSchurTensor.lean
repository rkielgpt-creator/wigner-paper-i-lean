module
public import ShearSchurOutput

@[expose] public section

/-! # Tensor products of the positive eigenfunction and phase -/
noncomputable section
namespace Flandrin.ShearSchur
open MeasureTheory
open scoped ComplexConjugate

variable {K : ℝ → ℝ → ℂ} {L : ℝ} {d : ℕ}

theorem Datum.gram_measurable (h : Datum K L) (d : ℕ) :
    Measurable (Function.uncurry (gram d K)) := by
  let g := fun p : Xspace d × Xspace d => fun x : Xspace d =>
    conj (tensor d K x p.1) * tensor d K x p.2
  have hc : Continuous (Function.uncurry g) := by
    exact ((h.tensor_cont d).comp (show Continuous
      (fun p : (Xspace d × Xspace d) × Xspace d => (p.2,p.1.1)) by fun_prop)).star.mul
      ((h.tensor_cont d).comp (show Continuous
      (fun p : (Xspace d × Xspace d) × Xspace d => (p.2,p.1.2)) by fun_prop))
  exact (StronglyMeasurable.integral_prod_right (f := g) hc.stronglyMeasurable).measurable

theorem gram_swap (K : ℝ → ℝ → ℂ) (y z : Xspace d) : gram d K z y = conj (gram d K y z) := by
  rw [gram,gram,←integral_conj]
  simp only [map_mul,starRingEnd_self_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

theorem gram_tensor (K : ℝ → ℝ → ℂ) (y z : Xspace d) :
    gram d K y z = ∏ i, ∫ x, conj (K x (y i)) * K x (z i) := by
  simp only [gram,tensor,map_prod,← Finset.prod_mul_distrib]
  exact integral_fintype_prod_eq_prod (μ := fun _ : Fin d => (volume : Measure ℝ))
    (fun i x => conj (K x (y i)) * K x (z i))

structure Weighted (K : ℝ → ℝ → ℂ) (L : ℝ) (w : Xspace d → ℝ) : Prop where
  cont : Continuous w
  mem : MemLp w 2 volume
  pos : ∀ y, 0 < w y
  int : ∀ y, Integrable (fun z => ‖gram d K y z‖ * w z) volume
  value : ∀ y, (∫ z, ‖gram d K y z‖ * w z) = L^d * w y

theorem Datum.tensor_weight (h : Datum K L) (d : ℕ) : ∃ w : Xspace d → ℝ, Weighted K L w := by
  obtain ⟨w,hc,hm,hp,he⟩ := h.eigen
  let W := fun y : Xspace d => ∏ i, w (y i)
  have hw : Continuous W := by unfold W;fun_prop
  refine ⟨W,hw,?_,fun y => Finset.prod_pos (fun i _ => hp _),?_,?_⟩
  · apply (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mpr
    simp only [W,norm_prod,←Finset.prod_pow]
    exact Integrable.fintype_prod (μ := fun _ : Fin d => (volume : Measure ℝ))
      (f := fun _ x => ‖w x‖^2) (fun _ => hm.norm.integrable_sq)
  · intro y
    simp only [gram_tensor,norm_prod,W,←Finset.prod_mul_distrib]
    exact Integrable.fintype_prod (μ := fun _ : Fin d => (volume : Measure ℝ))
      (f := fun i z => ‖∫ x, conj (K x (y i)) * K x z‖ * w z) (fun i => (he (y i)).1)
  · intro y
    simp only [gram_tensor,norm_prod,W,←Finset.prod_mul_distrib]
    refine (integral_fintype_prod_eq_prod (μ := fun _ : Fin d => (volume : Measure ℝ))
      (fun i z => ‖∫ x, conj (K x (y i)) * K x z‖ * w z)).trans ?_
    simp only [(fun i => (he (y i)).2),Finset.prod_mul_distrib,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin]

theorem Datum.tensor_phase (h : Datum K L) (d : ℕ) :
    ∃ f : Xspace d → ℂ, Continuous f ∧ (∀ y, ‖f y‖ = 1) ∧
      ∀ y z, gram d K y z = f y * conj (f z) * (‖gram d K y z‖ : ℂ) := by
  obtain ⟨f,hc,hn,he⟩ := h.phase
  refine ⟨fun y => ∏ i, f (y i),by fun_prop,fun y => ?_,fun y z => ?_⟩
  · simp [norm_prod,hn]
  · rw [gram_tensor,norm_prod,Complex.ofReal_prod,map_prod,
      ←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => he _ _

#print axioms Datum.tensor_weight
#print axioms Datum.tensor_phase
end Flandrin.ShearSchur
