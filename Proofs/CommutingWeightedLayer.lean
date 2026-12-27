module
public import CutClock
public import LayerProduct

@[expose] public section
namespace Flandrin
open MeasureTheory Real Set Finset ProbabilityTheory
open scoped BigOperators
noncomputable section
theorem exp_cut_threshold {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[SigmaFinite μ]
 (F W:Ω→ℝ)(hm:Measurable F)(hp:∀ᵐ x ∂μ,0≤F x)(hw:Integrable W μ)(s:ℝ)(hs:0<s)(L:ℝ)(hl:0≤L)
 (he:L<∫x,exp (-(s*F x))*W x ∂μ):
 ∃R:ℝ,0<R∧L<∫x in {x|F x≤R},W x ∂μ:=by
 letI:=isProbabilityMeasure_expMeasure hs
 have hi:Integrable (Function.uncurry fun t x=>if F x≤t then W x else 0) ((expMeasure s).prod μ):=
  (hw.comp_snd (expMeasure s)).indicator (measurableSet_le (hm.comp measurable_snd) measurable_fst)
 have hc(t:ℝ):(∫x in {x|F x≤t},W x ∂μ)=∫x,(if F x≤t then W x else 0) ∂μ:=(integral_indicator (measurableSet_le hm measurable_const)).symm
 have hr:(∫t,∫x in {x|F x≤t},W x ∂μ ∂expMeasure s)=∫x,exp (-(s*F x))*W x ∂μ:=by
  simp_rw [hc];rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [hp] with x hx
  simp_rw [show ∀t:ℝ,(if F x≤t then W x else 0)=(if F x≤t then (1:ℝ) else 0)*W x by intro t;split<;>simp]
  rw [integral_mul_const,exp_survival s (F x) hs hx]
 by_contra! h
 have hall:∀ᵐ t ∂expMeasure s,(∫x in {x|F x≤t},W x ∂μ)≤L:=(expMeasure_ae_pos _).mono fun t ht=>h t ht
 have hx:Integrable (fun t=>∫x in {x|F x≤t},W x ∂μ) (expMeasure s):=
  Integrable.of_integral_ne_zero (hr.trans_ne ((hl.trans_lt he).ne'))
 have H:=integral_mono_ae hx (integrable_const (μ:=expMeasure s) L) hall
 rw [hr,integral_const] at H;simpa using (not_lt_of_ge (by simpa using H) he)
def commonTensor {d:ℕ}(f:Fin d→ℝ→ℝ)(x:Fin d→ℝ):ℝ:=∏i,f i (x i)
theorem commonTensor_int {d:ℕ}(f:Fin d→ℝ→ℝ):
 (∫x, commonTensor f x ∂radiiAxis d)=∏i,∫y,f i y ∂posAxis:=by
 letI : SigmaFinite posAxis:=by unfold posAxis;infer_instance
 exact integral_fintype_prod_eq_prod (μ:=fun _:Fin d=>posAxis) f
theorem commonTensor_integrable {d:ℕ}(f:Fin d→ℝ→ℝ)(h:∀i,Integrable (f i) posAxis):
 Integrable (commonTensor f) (radiiAxis d):=by
 letI : SigmaFinite posAxis:=by unfold posAxis;infer_instance
 exact Integrable.fintype_prod (μ:=fun _:Fin d=>posAxis) h
theorem commonTensor_mul {d:ℕ}(f g:Fin d→ℝ→ℝ)(x:Fin d→ℝ):
 commonTensor (fun i y=>f i y*g i y) x=commonTensor f x*commonTensor g x:=Finset.prod_mul_distrib
theorem signed_affine_tensor_int {d:ℕ}(H:(Fin d→ℝ)→ℝ)(U V:Fin d→ℝ→ℝ)(c:ℝ)
 (hu:∀i,Integrable (U i) posAxis)(hv:∀i,Integrable (V i) posAxis)
 (eq:H=ᵐ[radiiAxis d] (fun x=>commonTensor U x+c*commonTensor V x)):
 (∫x,H x ∂radiiAxis d)=(∏i,∫y,U i y ∂posAxis)+c*(∏i,∫y,V i y ∂posAxis):=by
 have H1:=commonTensor_integrable U hu
 have H2:=commonTensor_integrable V hv
 calc
  _ = (∫x,commonTensor U x+c*commonTensor V x ∂radiiAxis d):=integral_congr_ae eq
  _ = (∫x,commonTensor U x ∂radiiAxis d)+(∫x,c*commonTensor V x ∂radiiAxis d):=integral_add H1 (H2.const_mul c)
  _ = _:=by rw [integral_const_mul,commonTensor_int,commonTensor_int]
theorem weighted_layer_product {d:ℕ}(k:Fin d→ℕ)(F:(Fin d→ℝ)→ℝ)(s c:ℝ)
 (u v:Fin d→ℝ→ℝ)(hu:∀i,Integrable (fun y=>u i y*radial (k i) 1 y) posAxis)
 (hv:∀i,Integrable (fun y=>v i y*radial (k i) 1 y) posAxis)
 (h:∀ᵐ x ∂radiiAxis d,exp (-(s*F x))=(∏i,u i (x i))+c*∏i,v i (x i)):
 (∫x,exp (-(s*F x))*modeWeight k 1 x ∂radiiAxis d)=
 (∏i,∫y,u i y*radial (k i) 1 y ∂posAxis)+c*∏i,∫y,v i y*radial (k i) 1 y ∂posAxis:=by
 let w:=fun (i:Fin d)(y:ℝ)=>radial (k i) 1 y
 apply signed_affine_tensor_int _ (fun i y=>u i y*w i y) (fun i y=>v i y*w i y) c hu hv
 filter_upwards [h] with x hx
 change exp (-(s*F x))*commonTensor w x=_
 change exp (-(s*F x))=commonTensor u x+c*commonTensor v x at hx
 rw [hx,commonTensor_mul,commonTensor_mul,add_mul,mul_assoc]
#print axioms exp_cut_threshold
#print axioms weighted_layer_product
end
end Flandrin