module
public import PaperOneTrapassoCompactGraphBound
public import PaperOneTrapassoGraphRepresentation

@[expose] public section

/-!
# Compact test exhaustion and the literal Prop3.2 limit

At a fixed positive lower cutoff, the actual physical graph kernel
is bounded by 1/(2πε). Schwartz L¹ supplies the genuine product-space
dominator for compact test cutoffs. Their actual L² energies can
only decrease. Thus the compact uniform estimate extends to every
Schwartz pair, without an abstract density or an assumed operator.
The already verified physical Prop3.2 limit then gives the literal
strict-subgraph Wigner integral bound.
-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set Filter MeasureTheory Wigner.Fock Wigner.NegativeCorrection
open scoped SchwartzMap ComplexConjugate Topology ENNReal
local notation "μ₂" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def compactSchwartzTestDot (H : ℝ) (u : 𝓢(ℝ,ℂ)) : ℝ→ℂ :=
  (Icc (-H) H).indicator (u : ℝ→ℂ)

theorem compactSchwartzTest_norm_le_dot (H : ℝ) (u : 𝓢(ℝ,ℂ)) (x : ℝ) :
    ‖compactSchwartzTestDot H u x‖≤‖u x‖ := by
  unfold compactSchwartzTestDot
  by_cases hx : x∈Icc (-H) H
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx,norm_zero]
    exact norm_nonneg _

theorem compactSchwartzTest_energy_le_dot (H : ℝ) (u : 𝓢(ℝ,ℂ)) :
    Real.sqrt (∫ x,‖compactSchwartzTestDot H u x‖^2)≤
      Real.sqrt (∫ x,‖u x‖^2) := by
  have hu : MemLp (u : ℝ→ℂ) 2 volume := u.memLp _ (by norm_num) _
  have hU : MemLp (compactSchwartzTestDot H u) 2 volume :=
    hu.indicator measurableSet_Icc.nullMeasurableSet
  apply Real.sqrt_le_sqrt
  exact integral_mono ((memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mp hU)
    ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu)
    (fun x=>pow_le_pow_left₀ (norm_nonneg _) (compactSchwartzTest_norm_le_dot H u x) 2)

/-- Actual compact test pairs converge to the true full physical
truncated pairing at each positive ε. The dominator is the genuine
Schwartz L¹ product times the native kernel cap. -/
theorem physicalGraph_compact_pair_tendsto_dot (f : ℝ→ℝ) (hf : Continuous f)
    {ε : ℝ} (hε : 0<ε) (u v : 𝓢(ℝ,ℂ)) :
    Tendsto (fun H : ℝ=>schurPairDot volume volume (fun z=>physicalGraphKernelDot f ε z.1 z.2)
      (compactSchwartzTestDot H u) (compactSchwartzTestDot H v)) atTop
      (𝓝 (physicalGraphPairingDot f ε u v)) := by
  unfold schurPairDot physicalGraphPairingDot
  apply tendsto_integral_filter_of_dominated_convergence
    (fun z : ℝ×ℝ=>(2*Real.pi*ε)⁻¹*(‖v z.1‖*‖u z.2‖))
  · exact Filter.Eventually.of_forall fun H=>by
      have hU : Measurable (compactSchwartzTestDot H u) := u.continuous.measurable.indicator measurableSet_Icc
      have hV : Measurable (compactSchwartzTestDot H v) := v.continuous.measurable.indicator measurableSet_Icc
      exact (((Complex.continuous_conj.measurable.comp (hV.comp measurable_fst)).mul
        (physicalGraphKernel_measurable_dot f hf ε)).mul (hU.comp measurable_snd)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun H=>Filter.Eventually.of_forall fun z=>by
      rw [norm_mul,norm_mul,Complex.norm_conj]
      calc
        _ ≤ (‖v z.1‖*‖physicalGraphKernelDot f ε z.1 z.2‖)*‖compactSchwartzTestDot H u z.2‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (compactSchwartzTest_norm_le_dot H v z.1) (norm_nonneg _))
            (norm_nonneg _)
        _ ≤ (‖v z.1‖*(2*Real.pi*ε)⁻¹)*‖compactSchwartzTestDot H u z.2‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (physicalGraphKernel_norm_le_dot f hε z.1 z.2) (norm_nonneg _))
            (norm_nonneg _)
        _ ≤ (‖v z.1‖*(2*Real.pi*ε)⁻¹)*‖u z.2‖ :=
          mul_le_mul_of_nonneg_left (compactSchwartzTest_norm_le_dot H u z.2) (by positivity)
        _ = _ := by ring
  · exact (v.integrable.norm.mul_prod u.integrable.norm).const_mul _
  · exact Filter.Eventually.of_forall fun z=>by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (|z.1|+|z.2|)] with H hH
      have hx : z.1∈Icc (-H) H :=
        ⟨by linarith [neg_abs_le z.1,abs_nonneg z.2],by linarith [le_abs_self z.1,abs_nonneg z.2]⟩
      have hy : z.2∈Icc (-H) H :=
        ⟨by linarith [neg_abs_le z.2,abs_nonneg z.1],by linarith [le_abs_self z.2,abs_nonneg z.1]⟩
      simp only [compactSchwartzTestDot,Set.indicator_of_mem hx,Set.indicator_of_mem hy,graphWavePairDot]
      ring

/-- A uniform actual compact bound, once proved for the literal
kernel, extends with no constant loss to actual Schwartz tests. -/
theorem physicalGraph_bound_of_compact_dot (f : ℝ→ℝ) (hf : Continuous f)
    {ε : ℝ} (hε : 0<ε) {C : ℝ} (hC : 0≤C)
    (hCompact : ∀ (A B : ℝ), A≤B→∀ (u v : ℝ→ℂ),
      Measurable u→Measurable v→MemLp u 2 volume→MemLp v 2 volume→
      (∀ y∉Icc A B,u y=0)→(∀ x∉Icc A B,v x=0)→
      ‖schurPairDot volume volume (fun z=>physicalGraphKernelDot f ε z.1 z.2) u v‖≤
        C*(Real.sqrt (∫ x,‖v x‖^2)*Real.sqrt (∫ y,‖u y‖^2)))
    (u v : 𝓢(ℝ,ℂ)) :
    ‖physicalGraphPairingDot f ε u v‖≤
      C*(‖v.toLp 2 (volume : Measure ℝ)‖*‖u.toLp 2 (volume : Measure ℝ)‖) := by
  have hu : MemLp (u : ℝ→ℂ) 2 volume := u.memLp _ (by norm_num) _
  have hv : MemLp (v : ℝ→ℂ) 2 volume := v.memLp _ (by norm_num) _
  suffices h : ‖physicalGraphPairingDot f ε u v‖≤
      C*(Real.sqrt (∫ x,‖v x‖^2)*Real.sqrt (∫ y,‖u y‖^2)) by
    rw [l2_energy_toLp_dot hu,l2_energy_toLp_dot hv] at h
    rw [SchwartzMap.toLp_of_ne_zero v (by norm_num : (2:ℝ≥0∞)≠0),
      SchwartzMap.toLp_of_ne_zero u (by norm_num : (2:ℝ≥0∞)≠0)]
    exact h
  apply le_of_tendsto (continuous_norm.continuousAt.tendsto.comp
    (physicalGraph_compact_pair_tendsto_dot f hf hε u v))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH
  let U := compactSchwartzTestDot H u
  let V := compactSchwartzTestDot H v
  have hU : MemLp U 2 volume := hu.indicator measurableSet_Icc.nullMeasurableSet
  have hV : MemLp V 2 volume := hv.indicator measurableSet_Icc.nullMeasurableSet
  have hUS : ∀ y∉Icc (-H) H,U y=0 := fun _ hy=>Set.indicator_of_notMem hy _
  have hVS : ∀ x∉Icc (-H) H,V x=0 := fun _ hx=>Set.indicator_of_notMem hx _
  have h := hCompact (-H) H (by linarith) U V
    (u.continuous.measurable.indicator measurableSet_Icc)
    (v.continuous.measurable.indicator measurableSet_Icc) hU hV hUS hVS
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul (compactSchwartzTest_energy_le_dot H v)
    (compactSchwartzTest_energy_le_dot H u) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hC)

/-- The verified physical Prop3.2 limit carries the uniform
truncation norm bound to the genuine cross Wigner form, with only
the half-identity term added. -/
theorem physicalSubgraph_bound_of_truncation_dot (f : ℝ→ℝ) (hf : Continuous f)
    {C : ℝ} (hTrunc : ∀ ε>0,∀ u v : 𝓢(ℝ,ℂ),
      ‖physicalGraphPairingDot f ε u v‖≤
        C*(‖v.toLp 2 (volume : Measure ℝ)‖*‖u.toLp 2 (volume : Measure ℝ)‖))
    (u v : 𝓢(ℝ,ℂ)) :
    ‖subgraphForm f u v‖≤(C+1/2)*(‖v.toLp 2 (volume : Measure ℝ)‖*
      ‖u.toLp 2 (volume : Measure ℝ)‖) := by
  let U := u.toLp 2 (volume : Measure ℝ)
  let V := v.toLp 2 (volume : Measure ℝ)
  have hL : ‖subgraphForm f u v-(1/2:ℂ)*inner ℂ V U‖≤C*(‖V‖*‖U‖) := by
    apply le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (physicalGraph_propositionThreeTwo_dot f hf u v))
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hTrunc ε hε u v
  have he : ‖(1/2:ℂ)*inner ℂ V U‖≤(1/2:ℝ)*(‖V‖*‖U‖) := by
    rw [norm_mul]
    have hh : ‖(1/2:ℂ)‖=(1/2:ℝ) := by norm_num [norm_div]
    rw [hh]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by norm_num)
  calc
    _ = ‖(subgraphForm f u v-(1/2:ℂ)*inner ℂ V U)+(1/2:ℂ)*inner ℂ V U‖ := by rw [sub_add_cancel]
    _ ≤ ‖subgraphForm f u v-(1/2:ℂ)*inner ℂ V U‖+‖(1/2:ℂ)*inner ℂ V U‖ := norm_add_le _ _
    _ ≤ C*(‖V‖*‖U‖)+(1/2:ℝ)*(‖V‖*‖U‖) := add_le_add hL he
    _ = _ := by ring

#print axioms compactSchwartzTest_norm_le_dot
#print axioms compactSchwartzTest_energy_le_dot
#print axioms physicalGraph_compact_pair_tendsto_dot
#print axioms physicalGraph_bound_of_compact_dot
#print axioms physicalSubgraph_bound_of_truncation_dot
end Wigner.PaperOneTrapasso
