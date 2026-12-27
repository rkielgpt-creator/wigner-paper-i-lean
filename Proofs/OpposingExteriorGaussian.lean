module
public import OpposingExteriorChart
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Exterior
open MeasureTheory Set Filter
open scoped ComplexConjugate SchwartzMap ContDiff

theorem weight_norm {δ : ℝ} (hδ : 0 < δ) (W : ℝ) (v : 𝓢(ℝ,ℂ)) :
    (∫ x in Ioo (0:ℝ) (W^2), Real.exp (-δ*x)*‖v x‖) ≤
      Real.sqrt (1/(2*δ))*‖v.toLp 2 volume‖ := by
  let S := Ioo (0:ℝ) (W^2)
  let w := fun x : ℝ => Real.exp (-δ*x)
  have hw : Continuous w := by unfold w; fun_prop
  have hm : MemLp w (ENNReal.ofReal 2) (volume.restrict S) := by
    rw [ENNReal.ofReal_ofNat,memLp_two_iff_integrable_sq hw.aestronglyMeasurable]
    exact ((hw.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hv := v.memLp 2 two_ne_zero volume
  have hf : MemLp (fun x => ‖v x‖) (ENNReal.ofReal 2) (volume.restrict S) := by
    rw [ENNReal.ofReal_ofNat]
    exact hv.norm.restrict S
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ (fun x => Real.exp_nonneg (-δ*x))) (ae_of_all _ (fun x => norm_nonneg (v x))) hm hf
  have hcs : (∫ x in S, w x*‖v x‖) ≤
      Real.sqrt (∫ x in S, (w x)^2)*Real.sqrt (∫ x in S, ‖v x‖^2) := by
    simpa only [Real.rpow_two,Real.sqrt_eq_rpow] using h
  have hw2 : (∫ x in S, (w x)^2) ≤ 1/(2*δ) := by
    have he (x : ℝ) : (w x)^2 = Real.exp ((-2*δ)*x) := by
      unfold w
      rw [pow_two,← Real.exp_add]
      congr 1
      ring
    simp_rw [he]
    have hi : IntegrableOn (fun x : ℝ => Real.exp ((-2*δ)*x)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    refine (setIntegral_mono_set hi (ae_of_all _ (fun _ => Real.exp_nonneg _))
      (ae_of_all _ (fun x (hx : x ∈ S) => hx.1))).trans_eq ?_
    rw [integral_exp_mul_Ioi (by linarith : -2*δ<0)]
    simp
  have hv2 : (∫ x in S, ‖v x‖^2) ≤ ∫ x, ‖v x‖^2 :=
    setIntegral_le_integral hv.norm.integrable_sq (ae_of_all _ (fun _ => sq_nonneg _))
  rw [SchwartzMap.toLp_of_ne_zero _ two_ne_zero,← separatedEnergy_norm_toLp_dot hv]
  exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hw2) (Real.sqrt_le_sqrt hv2)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- The exterior envelope acts on the two L² tests with a uniform cost
even when the energy box grows to infinity and approaches the axes. -/
theorem gaussian_pair {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (W : ℝ) (v f : 𝓢(ℝ,ℂ)) {K : ℝ → ℝ → ℂ}
    (hK : ∀ U V : ℝ, 0 < U → 0 < V → ‖K U V‖ ≤ C * Real.exp (-δ*(U+V))) :
    ‖∫ p, K p.1 p.2 * (conj (v p.1)*f p.2) ∂retainedUVMeasure W‖ ≤
      C/(2*δ) * (‖v.toLp 2 volume‖*‖f.toLp 2 volume‖) := by
  let S := Ioo (0:ℝ) (W^2)
  let A := fun (g : 𝓢(ℝ,ℂ)) (x : ℝ) => Real.exp (-δ*x)*‖g x‖
  have hA (g : 𝓢(ℝ,ℂ)) : IntegrableOn (A g) S := by
    have ha : Continuous (A g) := by unfold A; fun_prop
    exact (ha.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hi := ((hA v).mul_prod (hA f)).const_mul C
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    have h := hK p.1 p.2 hp.1.1 hp.2.1
    rw [mul_add,Real.exp_add] at h
    rw [norm_mul,norm_mul,Complex.norm_conj]
    exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by unfold A; ring)
  · rw [integral_const_mul,integral_prod_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (weight_norm hδ W v) (weight_norm hδ W f)
      (integral_nonneg (fun _ => by positivity)) (by positivity)) hC).trans_eq ?_
    calc
      _ = C * (Real.sqrt (1/(2*δ)))^2 * (‖v.toLp 2 volume‖*‖f.toLp 2 volume‖) := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity)]; ring

end Wigner.Opposing.Tube.Exterior
