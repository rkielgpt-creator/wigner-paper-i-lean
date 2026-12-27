module
public import ModeCDF
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section
namespace Flandrin
open Set MeasureTheory Filter Finset
open scoped Topology BigOperators
noncomputable section
theorem sum_ae_ne {d:ℕ} (μ:Fin (d+1)→Measure ℝ)
    [∀ i,SigmaFinite (μ i)] [∀ i,NullSingletonClass (μ i)] (R:ℝ) :
    ∀ᵐ x ∂Measure.pi μ, (∑ i,x i)≠R := by
  let ν := Measure.pi (fun i : Fin d => μ i.succ)
  let P (u:ℝ) (x:Fin d→ℝ) := u + ∑ i,x i ≠ R
  have hm : MeasurableSet {p:ℝ×(Fin d→ℝ) | P p.1 p.2} :=
    by
      let T (p:ℝ×(Fin d→ℝ)) := p.1+∑ i,p.2 i
      have hT : Measurable T := by unfold T; fun_prop
      exact (measurableSet_eq_fun hT (measurable_const (a:=R))).compl
  have h : ∀ᵐ p:ℝ×(Fin d→ℝ) ∂(μ 0).prod ν, P p.1 p.2 := by
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    apply (Measure.ae_ae_comm hm).mpr
    filter_upwards with x
    filter_upwards [(μ 0).ae_ne (R-∑ i,x i)] with t ht
    exact fun h => ht (by linarith)
  have H := (measurePreserving_piFinSuccAbove μ 0).quasiMeasurePreserving.ae h
  filter_upwards [H] with x hx
  rw [Fin.sum_univ_succ]
  simpa [P,ν,Fin.tail] using hx
theorem threshold_cont {Ω E:Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ:Measure Ω) (S:Ω→ℝ) (hS:Measurable S) (hN:∀t,∀ᵐ x ∂μ,S x≠t)
    (W:Ω→E) (hW:Integrable W μ) : Continuous (fun t:ℝ => ∫ x in {x| S x≤t},W x ∂μ) := by
  have h (t:ℝ) : (∫ x in {x|S x≤t},W x ∂μ) = ∫ x, (if S x≤t then W x else 0) ∂μ :=
    (integral_indicator (measurableSet_le hS measurable_const)).symm
  simp_rw [h]
  apply continuous_iff_continuousAt.mpr
  intro R
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖W x‖)
  · exact Eventually.of_forall fun t => hW.aestronglyMeasurable.indicator (measurableSet_le hS measurable_const)
  · apply Eventually.of_forall; intro t
    exact Eventually.of_forall (fun x => by split_ifs <;> simp)
  · exact hW.norm
  · filter_upwards [hN R] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [eventually_gt_nhds h] with t ht
      simp [ht.le,h.le]
    · apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [eventually_lt_nhds h] with t ht
      simp [not_le_of_gt h,not_le_of_gt ht]
theorem modeCDF_cont {d:ℕ} (k:Fin (d+1)→ℕ) (a:Fin (d+1)→ℝ) (ha:∀i,0<a i) :
    Continuous (modeCDF k a) := by
  letI : SigmaFinite posAxis := by unfold posAxis; infer_instance
  letI : NullSingletonClass posAxis := by unfold posAxis; infer_instance
  exact threshold_cont _ _ (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i))
    (sum_ae_ne (fun _ => posAxis)) _ (mode_integrable k a ha)
#print axioms sum_ae_ne
#print axioms modeCDF_cont
end
end Flandrin
