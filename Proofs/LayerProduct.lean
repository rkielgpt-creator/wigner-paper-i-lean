module
public import UniformLayer
public import Mode

@[expose] public section
namespace Flandrin
open Set MeasureTheory Filter Finset
open scoped BigOperators
noncomputable section
theorem clipped_integrable {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (A:ℝ)
    (Q W:Ω→ℝ) (hq:Measurable Q) (hpos:∀ᵐ x ∂μ, 0≤Q x) (hw:Integrable W μ):
    Integrable (fun x=>max (A-Q x) 0 *W x) μ := by
  refine (hw.norm.const_mul (max A 0)).mono' (((measurable_const.sub hq).max measurable_const).aestronglyMeasurable.mul hw.aestronglyMeasurable) ?_
  filter_upwards [hpos] with x hx
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (le_max_right (A-Q x) 0)]
  exact mul_le_mul_of_nonneg_right (max_le_max_right 0 (by linarith:A-Q x≤A)) (abs_nonneg _)
theorem layer_change_exact {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [SigmaFinite μ]
    (A:ℝ) (F G W:Ω→ℝ) (hf:Measurable F) (hg:Measurable G)
    (hfpos:∀ᵐ x ∂μ,0≤F x) (hgpos:∀ᵐ x ∂μ,0≤G x)
    (hsupp:∀ᵐ x ∂μ,F x=G x ∨ (F x≤A ∧ G x≤A))
    (hw:Integrable W μ) :
    (∫r in Icc 0 A,∫x in {x|F x≤r},W x ∂μ)-
    (∫r in Icc 0 A,∫x in {x|G x≤r},W x ∂μ)=∫x,(G x-F x)*W x ∂μ := by
  rw [cutoff_uniform_layer μ F hf hfpos W hw A,cutoff_uniform_layer μ G hg hgpos W hw A,
    ←integral_sub (clipped_integrable μ A F W hf hfpos hw) (clipped_integrable μ A G W hg hgpos hw)]
  apply integral_congr_ae
  filter_upwards [hsupp] with x hx
  rcases hx with h|⟨hf,hg⟩
  · simp [h]
  · simp only [max_eq_left (sub_nonneg.mpr hf),max_eq_left (sub_nonneg.mpr hg)];ring
theorem layer_tensor_product {d:ℕ} (A a:ℝ) (F G:(Fin d→ℝ)→ℝ) (g w:Fin d→ℝ→ℝ)
    (hf:Measurable F) (hg:Measurable G) (hfpos:∀ᵐ x ∂radiiAxis d,0≤F x) (hgpos:∀ᵐ x ∂radiiAxis d,0≤G x)
    (hsupp:∀ᵐ x ∂radiiAxis d,F x=G x ∨ (F x≤A ∧ G x≤A))
    (hdef:∀ᵐ x ∂radiiAxis d,G x-F x=a*∏i,g i (x i)) (hw:∀i,Integrable (w i) posAxis) :
    (∫r in Icc 0 A,∫x in {x|F x≤r},(∏i,w i (x i)) ∂radiiAxis d)-
    (∫r in Icc 0 A,∫x in {x|G x≤r},(∏i,w i (x i)) ∂radiiAxis d)=
    a*∏i,∫y,g i y*w i y ∂posAxis := by
  letI : SigmaFinite posAxis := by unfold posAxis;infer_instance
  letI : SigmaFinite (radiiAxis d):=by unfold radiiAxis;infer_instance
  rw [layer_change_exact (radiiAxis d) A F G _ hf hg hfpos hgpos hsupp (Integrable.fintype_prod (μ:=fun _:Fin d=>posAxis) hw)]
  have he : (fun x:Fin d→ℝ=>(G x-F x)*(∏i,w i (x i)))=ᵐ[radiiAxis d] (fun x=> a*∏i,(g i (x i)*w i (x i))) := by
    filter_upwards [hdef] with x hx;rw [hx,Finset.prod_mul_distrib];ring
  rw [integral_congr_ae he,integral_const_mul]
  rw [show radiiAxis d=Measure.pi (fun _:Fin d=>posAxis) from rfl, integral_fintype_prod_eq_prod (μ:=fun _:Fin d=>posAxis) (fun i y=>g i y*w i y)]
#print axioms layer_tensor_product
end
end Flandrin