module
public import PacketSeries
public import ModeCompare
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
namespace Flandrin
open MeasureTheory ProbabilityTheory Complex Set Filter
open scoped BigOperators Topology
noncomputable section
def superMode {d:ℕ} (a:Fin d→ℝ) (z:Fin d→ℂ) (R:ℝ) : ℂ :=
  ∑' k:Fin d→ℕ, expCoeff z k * (modeCDF k a R:ℂ)
theorem super_bound_term {d:ℕ} (a:Fin (d+1)→ℝ) (ha:∀i,0<a i) (z:Fin (d+1)→ℂ) (k:Fin (d+1)→ℕ) (R:ℝ) :
    ‖expCoeff z k * (modeCDF k a R:ℂ)‖ ≤ ‖expCoeff z k‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (all_mode_unit_bound k a ha R)
theorem super_cont {d:ℕ} (a:Fin (d+1)→ℝ) (ha:∀i,0<a i) (z:Fin (d+1)→ℂ) : Continuous (superMode a z) := by
  apply continuous_tsum _ (integrable_count_iff.mp (coeff_L1 z))
  · exact super_bound_term a ha z
  · exact fun k=>continuous_const.mul (Complex.continuous_ofReal.comp (modeCDF_cont k a ha))
theorem super_bounded {d:ℕ} (a:Fin (d+1)→ℝ) (ha:∀i,0<a i) (z:Fin (d+1)→ℂ) (R:ℝ) :
    ‖superMode a z R‖ ≤ ∑' k, ‖expCoeff z k‖ := by
  exact tsum_of_norm_bounded (integrable_count_iff.mp (coeff_L1 z)).hasSum (fun k=>super_bound_term a ha z k R)
theorem coeff_tilt {d:ℕ} (z b:Fin d→ℂ) (k:Fin d→ℕ) :
    expCoeff z k * ∏ i,(b i)^(k i) = expCoeff (fun i=>z i*b i) k := by
  unfold expCoeff; rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _; rw [mul_pow]; ring
theorem super_transform {d:ℕ} (a:Fin (d+1)→ℝ) (ha:∀i,0<a i) (z:Fin (d+1)→ℂ) (s:ℝ) (hs:0<s) :
    (∫ R,superMode a z R ∂expMeasure s) =
      (∏ i,((a i/(a i+s):ℝ):ℂ)) * ∏ i,Complex.exp (z i*(((a i-s)/(a i+s):ℝ):ℂ)) := by
  letI := isProbabilityMeasure_expMeasure hs
  let u (k:Fin (d+1)→ℕ) (R:ℝ) := expCoeff z k * (modeCDF k a R:ℂ)
  have hu (k) : Continuous (u k) := continuous_const.mul (Complex.continuous_ofReal.comp (modeCDF_cont k a ha))
  have hi (k) : Integrable (u k) (expMeasure s) := (integrable_const ‖expCoeff z k‖).mono'
    (hu k).aestronglyMeasurable (Eventually.of_forall (super_bound_term a ha z k))
  have hS : Summable (fun k=>∫ R,‖u k R‖ ∂expMeasure s) :=
    (integrable_count_iff.mp (coeff_L1 z)).of_norm_bounded (fun k=>by
      rw [Real.norm_of_nonneg (integral_nonneg (fun R=>norm_nonneg _))]
      calc
        _ ≤ ∫ _ : ℝ, ‖expCoeff z k‖ ∂expMeasure s := integral_mono (hi k).norm (integrable_const _) (super_bound_term a ha z k)
        _ = _ := by simp)
  let b (i:Fin (d+1)) : ℂ := ((a i-s)/(a i+s):ℝ)
  let D : ℂ := ∏ i, ((a i/(a i+s):ℝ):ℂ)
  have hmode (k:Fin (d+1)→ℕ) : (∫ R,modeCDF k a R ∂expMeasure s) =
      ∏ i,(a i/(a i+s))*((a i-s)/(a i+s))^(k i) := by
    rw [expLaw_avg _ hs]; unfold clockAvg
    simp_rw [mul_assoc, integral_const_mul]; exact modeCDF_transform k a ha s hs
  have hT (k) : (∫ R,u k R ∂expMeasure s)=D*expCoeff (fun i=>z i*b i) k := by
    unfold u D
    rw [integral_const_mul,integral_complex_ofReal,hmode,Finset.prod_mul_distrib,Complex.ofReal_mul,Complex.ofReal_prod,Complex.ofReal_prod]
    simp only [Complex.ofReal_pow]
    rw [←coeff_tilt z b k]
    ring
  change (∫ R,∑' k,u k R ∂expMeasure s) = _
  rw [←integral_tsum_of_summable_integral_norm hi hS]
  simp_rw [hT]
  rw [tsum_mul_left,(coeff_hasSum (fun i=>z i*b i)).tsum_eq]
#print axioms super_transform
end
end Flandrin
