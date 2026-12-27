module
public import OpposingWideSigns

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Wide
open MeasureTheory Set
open scoped Real

/-- Independent dilations in the time and detuning coordinates. -/
theorem integral_rescale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (F : ℝ × ℝ → ℂ) :
    (∫ p : ℝ × ℝ, F (a*p.1,b*p.2)) = b⁻¹ • a⁻¹ • ∫ p, F p := by
  let A : ℝ ≃ᵐ ℝ := (Homeomorph.smul (isUnit_iff_ne_zero.2 ha.ne').unit).toMeasurableEquiv
  let B : ℝ ≃ᵐ ℝ := (Homeomorph.smul (isUnit_iff_ne_zero.2 hb.ne').unit).toMeasurableEquiv
  have h₁ : Measurable (fun x : ℝ => a • x) := by fun_prop
  have h₂ : Measurable (fun x : ℝ => b • x) := by fun_prop
  rw [Measure.volume_eq_prod]
  refine (integral_map_equiv (μ:=volume.prod volume) (A.prodCongr B) F).symm.trans ?_
  change (∫ p, F p ∂Measure.map (Prod.map (fun x : ℝ => a • x) (fun x : ℝ => b • x))
    (volume.prod volume)) = _
  rw [← Measure.map_prod_map volume volume h₁ h₂,Measure.map_addHaar_smul _ ha.ne',
    Measure.map_addHaar_smul _ hb.ne',Measure.prod_smul_right,Measure.prod_smul_left,
    integral_smul_measure,integral_smul_measure,Module.finrank_self,pow_one,pow_one,
    ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (inv_pos.mpr hb),abs_of_pos (inv_pos.mpr ha)]

theorem integral_chart {q K : ℝ} (hq : 0 < q) (hK : 0 < K) (F : ℝ × ℝ → ℂ) :
    ‖∫ p in retainedQuadrant, F p‖ =
      K*q^2 * ‖∫ p : ℝ × ℝ, retainedQuadrant.indicator F (q*p.1,2+K*q*p.2)‖ := by
  have hQ : MeasurableSet retainedQuadrant :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  let G := retainedQuadrant.indicator F
  have he := integral_rescale hq (mul_pos hK hq) (fun p => G ((0,2)+p))
  let _ : (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [integral_add_left_eq_self G] at he
  simp only [Prod.mk_add_mk,zero_add] at he
  rw [←integral_indicator hQ,he,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (K*q)⁻¹),abs_of_pos (inv_pos.mpr hq)]
  unfold G
  field_simp

#print axioms integral_rescale
#print axioms integral_chart
end Wigner.Opposing.Tube.Wide
