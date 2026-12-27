module
public import PaperOneTrapassoTruncatedMultiplier
public import PaperOneTrapassoDirichletValue

@[expose] public section

/-!
# Actual two-cutoff scalar multiplier limits in Proposition 3.2

Uses the genuine Dirichlet value and exact physical finite multiplier.
First H tends to infinity for fixed positive epsilon; then epsilon tends
to zero from above. The uniform estimate survives the first limit, so
both passages are suitable for the actual graph-pairing DCT. The sign
is the strict-subgraph cutoff minus half the identity.
-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Real Filter Set
open scoped Interval Topology

/-- Limit of the scaled sine primitive, with its sign distinguished. -/
def scaledSineLimitDot (s : ℝ) : ℝ :=
  if 0<s then Real.pi/2 else if s<0 then -(Real.pi/2) else 0

theorem scaledSinePrimitive_tendsto_dot (s : ℝ) :
    Tendsto (fun H => sinePrimitiveDot (s*H)) atTop (𝓝 (scaledSineLimitDot s)) := by
  rcases lt_trichotomy s 0 with hs|hs|hs
  · have ht : Tendsto (fun H : ℝ => (-s)*H) atTop atTop := by
      have h := (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_mul_const (neg_pos.mpr hs)
      simpa only [id_eq,mul_comm] using h
    have h := (sinePrimitive_tendsto_pi_div_two_dot.comp ht).neg
    have he (H : ℝ) : -sinePrimitiveDot ((-s)*H) = sinePrimitiveDot (s*H) := by
      rw [neg_mul,sinePrimitive_odd_dot,neg_neg]
    simp only [scaledSineLimitDot,not_lt_of_ge hs.le,ite_false,hs,ite_true]
    exact h.congr he
  · subst s
    simp [sinePrimitiveDot,scaledSineLimitDot]
  · have ht : Tendsto (fun H : ℝ => s*H) atTop atTop := by
      have h := (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_mul_const hs
      simpa only [id_eq,mul_comm] using h
    simpa only [scaledSineLimitDot,hs,ite_true,Function.comp_def] using sinePrimitive_tendsto_pi_div_two_dot.comp ht

/-- Actual multiplier after removing only the upper truncation. -/
def physicalInfiniteHilbertMultiplierDot (ε s : ℝ) : ℂ :=
  ((-(scaledSineLimitDot s - sinePrimitiveDot (s*ε))/Real.pi : ℝ):ℂ)

/-- Open lower-graph minus half identity multiplier after removing the
lower truncation too. Its boundary value is exactly zero. -/
def physicalGraphStepMultiplierDot (s : ℝ) : ℂ :=
  ((if 0<s then -(1/2) else if s<0 then 1/2 else 0 : ℝ):ℂ)

theorem scaledSineLimit_step_eq_dot (s : ℝ) :
    ((-scaledSineLimitDot s/Real.pi : ℝ):ℂ) = physicalGraphStepMultiplierDot s := by
  unfold scaledSineLimitDot physicalGraphStepMultiplierDot
  by_cases hs₁ : 0<s
  · simp only [hs₁,ite_true]
    congr 1
    field_simp [Real.pi_ne_zero]
  · by_cases hs₂ : s<0
    · simp only [hs₁,ite_false,hs₂,ite_true]
      congr 1
      field_simp [Real.pi_ne_zero]
    · simp [hs₁,hs₂]

/-- Actual product of scalar sign and primitive differences, valid on
all positive lower cutoffs and larger finite upper cutoffs. -/
theorem physicalTruncatedHilbertMultiplier_primitive_dot (s : ℝ) {ε H : ℝ}
    (hε : 0<ε) (hEH : ε≤H) :
    physicalTruncatedHilbertMultiplierDot ε H s =
      ((-(sinePrimitiveDot (s*H)-sinePrimitiveDot (s*ε))/Real.pi : ℝ):ℂ) := by
  rw [physicalTruncatedHilbertMultiplier_sine_dot s hε hEH,
    scaledSineIntegral_eq_dot s hε hEH,← sinePrimitive_diff_dot]

theorem physicalTruncatedHilbertMultiplier_tendsto_upper_dot (ε s : ℝ) (hε : 0<ε) :
    Tendsto (fun H => physicalTruncatedHilbertMultiplierDot ε H s) atTop
      (𝓝 (physicalInfiniteHilbertMultiplierDot ε s)) := by
  have ht := ((scaledSinePrimitive_tendsto_dot s).sub_const (sinePrimitiveDot (s*ε))).neg.div_const Real.pi
  have hc := (Complex.continuous_ofReal.tendsto _).comp ht
  refine hc.congr' ?_
  filter_upwards [eventually_ge_atTop ε] with H hH
  exact (physicalTruncatedHilbertMultiplier_primitive_dot s hε hH).symm

theorem physicalInfiniteHilbertMultiplier_norm_le_dot (ε s : ℝ) (hε : 0<ε) :
    ‖physicalInfiniteHilbertMultiplierDot ε s‖ ≤ 6/Real.pi := by
  apply le_of_tendsto (physicalTruncatedHilbertMultiplier_tendsto_upper_dot ε s hε).norm
  filter_upwards [eventually_ge_atTop ε] with H hH
  exact physicalTruncatedHilbertMultiplier_norm_le_dot s hε hH

theorem physicalInfiniteHilbertMultiplier_tendsto_zero_dot (s : ℝ) :
    Tendsto (fun ε => physicalInfiniteHilbertMultiplierDot ε s) (𝓝[>] 0)
      (𝓝 (physicalGraphStepMultiplierDot s)) := by
  have hS : Tendsto (fun ε : ℝ => sinePrimitiveDot (s*ε)) (𝓝[>] 0) (𝓝 0) := by
    have hInner : Tendsto (fun ε : ℝ => s*ε) (𝓝[>] 0) (𝓝 (s*0)) :=
      ((continuous_const.mul continuous_id : Continuous (fun x : ℝ => s*x)).tendsto 0).mono_left nhdsWithin_le_nhds
    have h := (sinePrimitive_continuous_dot.tendsto (s*0)).comp hInner
    simpa only [Function.comp_def,mul_zero,sinePrimitiveDot,intervalIntegral.integral_same] using h
  have ht : Tendsto (fun ε : ℝ => -(scaledSineLimitDot s-sinePrimitiveDot (s*ε))/Real.pi)
      (𝓝[>] 0) (𝓝 (-(scaledSineLimitDot s-0)/Real.pi)) :=
    (tendsto_const_nhds.sub hS).neg.div_const Real.pi
  have hc := (Complex.continuous_ofReal.tendsto _).comp ht
  simpa only [Function.comp_def,physicalInfiniteHilbertMultiplierDot,sub_zero,scaledSineLimit_step_eq_dot] using hc

/-- The sign function and the infinite multiplier are genuinely measurable,
needed by the DCT for arbitrary continuous graph levels. -/
theorem scaledSineLimit_measurable_dot : Measurable scaledSineLimitDot := by
  unfold scaledSineLimitDot
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const)

theorem physicalInfiniteHilbertMultiplier_measurable_dot (ε : ℝ) :
    Measurable (physicalInfiniteHilbertMultiplierDot ε) := by
  unfold physicalInfiniteHilbertMultiplierDot
  exact Complex.continuous_ofReal.measurable.comp
    ((scaledSineLimit_measurable_dot.sub
      (sinePrimitive_continuous_dot.measurable.comp (measurable_id.mul measurable_const))).neg.div_const _)

theorem physicalTruncatedHilbertMultiplier_measurable_dot {ε H : ℝ}
    (hε : 0<ε) (hEH : ε≤H) : Measurable (physicalTruncatedHilbertMultiplierDot ε H) := by
  have he : physicalTruncatedHilbertMultiplierDot ε H =
      fun s => ((-(sinePrimitiveDot (s*H)-sinePrimitiveDot (s*ε))/Real.pi : ℝ):ℂ) :=
    funext fun s => physicalTruncatedHilbertMultiplier_primitive_dot s hε hEH
  rw [he]
  exact Complex.continuous_ofReal.measurable.comp
    (((sinePrimitive_continuous_dot.measurable.comp (measurable_id.mul measurable_const)).sub
      (sinePrimitive_continuous_dot.measurable.comp (measurable_id.mul measurable_const))).neg.div_const _)

#print axioms scaledSinePrimitive_tendsto_dot
#print axioms scaledSineLimit_step_eq_dot
#print axioms physicalTruncatedHilbertMultiplier_primitive_dot
#print axioms physicalTruncatedHilbertMultiplier_tendsto_upper_dot
#print axioms physicalInfiniteHilbertMultiplier_norm_le_dot
#print axioms physicalInfiniteHilbertMultiplier_tendsto_zero_dot
#print axioms scaledSineLimit_measurable_dot
#print axioms physicalInfiniteHilbertMultiplier_measurable_dot
#print axioms physicalTruncatedHilbertMultiplier_measurable_dot
end Wigner.PaperOneTrapasso
