module
public import CommutingWeightedLayer
public import CommutingTiltBaseline

@[expose] public section
namespace Flandrin
open Real MeasureTheory Set Finset
noncomputable section
def logProductEnergy {d:ℕ}(E b a:ℝ)(g:ℝ→ℝ)(x:Fin d→ℝ):ℝ:=
 (∑i,logBasePotential E b (x i))-E*Real.log (1+(a/E)*∏i,g (x i))
theorem logProduct_exact {d:ℕ}{E b a:ℝ}(he:0<E)(hb:0≤b)(g:ℝ→ℝ)
 (x:Fin d→ℝ)(hx:∀i,0≤x i)(hp:0<1+(a/E)*∏i,g (x i)):
 exp (-(E⁻¹*logProductEnergy E b a g x))=
 (∏i,logBaseWeight E⁻¹ b (x i))+(a/E)*∏i,(logBaseWeight E⁻¹ b (x i)*g (x i)):=by
 have hsum:-(E⁻¹*logProductEnergy E b a g x)=(∑i,-(logBasePotential E b (x i)/E))+log (1+(a/E)*∏i,g (x i)):=by
  unfold logProductEnergy
  rw [Finset.sum_neg_distrib]
  simp only [div_eq_mul_inv,←Finset.sum_mul]
  field_simp [he.ne'] <;> ring
 rw [hsum,exp_add,exp_sum,exp_log hp]
 simp_rw [logBase_identity he hb (hx _)]
 rw [Finset.prod_mul_distrib];ring
theorem axis_ae_nonnegative (d:ℕ):∀ᵐ x ∂radiiAxis d,∀i,0≤x i:=by
 letI : SigmaFinite posAxis:=by unfold posAxis;infer_instance
 rw [ae_all_iff]
 intro i
 exact (Measure.tendsto_eval_ae_ae (μ:=fun _:Fin d=>posAxis) (i:=i)).eventually
  ((ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi).mono fun t ht=>ht.le)
theorem logProduct_threshold {d n:ℕ}{E b a L:ℝ}(he:0<E)(hb:0≤b)(g:ℝ→ℝ)
 (hm:Measurable (logProductEnergy (d:=d) E b a g))(hpos:∀x:Fin d→ℝ, (∀i,0≤x i)→0≤logProductEnergy (d:=d) E b a g x)
 (hlog:∀x:Fin d→ℝ,(∀i,0≤x i)→0<1+(a/E)*∏i:Fin d,g (x i))
 (hU:Integrable (fun t=>logBaseWeight E⁻¹ b t*radial n 1 t) posAxis)
 (hV:Integrable (fun t=>(logBaseWeight E⁻¹ b t*g t)*radial n 1 t) posAxis)
 (hl:0≤L)(gain:L<(∫t,logBaseWeight E⁻¹ b t*radial n 1 t ∂posAxis)^d+
 (a/E)*(∫t,(logBaseWeight E⁻¹ b t*g t)*radial n 1 t ∂posAxis)^d):
 ∃R:ℝ,0<R∧L<∫x in {x|(logProductEnergy (d:=d) E b a g x)≤R},modeWeight (fun _=>n) 1 x ∂radiiAxis d:=by
 letI : SigmaFinite posAxis:=by unfold posAxis;infer_instance
 letI : SigmaFinite (radiiAxis d):=by unfold radiiAxis;infer_instance
 have hf:=weighted_layer_product (k:=fun _:Fin d=>n) (logProductEnergy E b a g) E⁻¹ (a/E)
  (fun _=>logBaseWeight E⁻¹ b) (fun _ t=>logBaseWeight E⁻¹ b t*g t) (fun _=>hU) (fun _=>hV)
  ((axis_ae_nonnegative d).mono fun x hx=>logProduct_exact he hb g x hx (hlog x hx))
 apply exp_cut_threshold _ _ _ hm ((axis_ae_nonnegative d).mono hpos) (mode_integrable (fun _:Fin d=>n) (1:Fin d→ℝ) (fun _=>zero_lt_one)) E⁻¹ (by positivity) L hl
 rw [hf];simpa using gain
#print axioms logProduct_exact
#print axioms logProduct_threshold
end
end Flandrin