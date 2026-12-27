module
public import ModeCDF

@[expose] public section
namespace Flandrin
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal BigOperators
noncomputable section
theorem exp_open_interval_pos (a u v:ℝ) (ha:0<a) (hu:0≤u) (huv:u<v) :
    0<expMeasure a (Ioo u v) := by
  rw [expMeasure_axis]
  apply pos_iff_ne_zero.mpr
  intro h
  have hh := withDensity_absolutelyContinuous' (μ:=posAxis) (f:=fun t=>ENNReal.ofReal (expWeight a t))
    (by unfold expWeight; fun_prop) (Eventually.of_forall fun t=>ENNReal.ofReal_ne_zero_iff.mpr (mul_pos ha (Real.exp_pos _)))
  have h0 := hh h
  unfold posAxis at h0
  rw [Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr (show Ioo u v ⊆ Ioi 0 from fun _ hx=>lt_of_le_of_lt hu hx.1)] at h0
  exact (isOpen_Ioo.measure_pos (volume:Measure ℝ) (Set.nonempty_Ioo.mpr huv)).ne' h0
theorem sum_open_slab_pos {d:ℕ} (a:Fin (d+1)→ℝ) (ha:∀i,0<a i) (u v:ℝ) (hu:0≤u) (huv:u<v) :
    0<expVector a {x | u<(∑ i,x i) ∧ (∑ i,x i)<v} := by
  let N : ℝ := d+1
  have hN : 0<N := by dsimp [N]; positivity
  let box := univ.pi (fun _ : Fin (d+1)=>Ioo (u/N) (v/N))
  have hsub : box ⊆ {x:Fin (d+1)→ℝ|u<(∑ i,x i) ∧ (∑ i,x i)<v} := by
    intro x hx
    have hh (i:Fin (d+1)) := hx i (mem_univ i)
    have h1 : (∑ _:Fin (d+1),u/N)<∑ i,x i := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _=>(hh i).1)
    have h2 : (∑ i,x i)<∑ _:Fin (d+1),v/N := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _=>(hh i).2)
    simpa [N, nsmul_eq_mul, mul_div_cancel₀, hN.ne'] using And.intro h1 h2
  apply lt_of_lt_of_le _ (measure_mono hsub)
  letI (i:Fin (d+1)) : IsProbabilityMeasure (expMeasure (a i)) := isProbabilityMeasure_expMeasure (ha i)
  unfold expVector box
  rw [Measure.pi_pi]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _=>(exp_open_interval_pos _ _ _ (ha i) (div_nonneg hu hN.le) ((div_lt_div_iff_of_pos_right hN).mpr huv)).ne'))
#print axioms sum_open_slab_pos
end
end Flandrin
