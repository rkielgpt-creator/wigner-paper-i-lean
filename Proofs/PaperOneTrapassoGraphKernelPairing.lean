module
public import PaperOneTrapassoActualMidpoint
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Actual midpoint kernel pairing and upper cutoff removal

The graph kernel is the original physical h=1 truncated kernel from
Trapasso Prop3.2. We work with the ordinary product Lebesgue integral
of the complex kernel against the actual Schwartz cross wave pair.
The determinant-one midpoint change is proved measure-preserving by
explicit measure-preserving shears and a swap, not by an assumed
Jacobian. For each positive lower cutoff the paired kernel is absolutely
integrable (Schwartz L¹ times constant 1/(2πε)), so the upper cutoff
can be removed by DCT. No lower-cutoff / uniform operator
norm conclusion in this module.
-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Real Set MeasureTheory Filter Wigner.Fock
open scoped SchwartzMap ComplexConjugate Topology

local notation "μ₂" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

/-- Physical coordinate change from midpoint and output−input offset
(m,t) to actual output and input (x,y). -/
def physicalMidpointChartDot : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun z := (z.1+z.2/2,z.1-z.2/2)
  invFun z := ((z.1+z.2)/2,z.1-z.2)
  left_inv z := by ext <;> dsimp <;> ring
  right_inv z := by ext <;> dsimp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The exact two-variable Lebesgue measure change as translated shears. -/
theorem physicalMidpointChart_measurePreserving_dot :
    MeasurePreserving physicalMidpointChartDot μ₂ μ₂ := by
  have hS : MeasurePreserving (Prod.swap : ℝ×ℝ → ℝ×ℝ) μ₂ μ₂ :=
    Measure.measurePreserving_swap
  have hA : MeasurePreserving (fun z : ℝ×ℝ => (z.1,z.2+z.1/2)) μ₂ μ₂ :=
    (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g:=fun t m : ℝ => m+t/2) (by fun_prop)
      (Filter.Eventually.of_forall fun t => (measurePreserving_add_right volume (t/2)).map_eq)
  have hB : MeasurePreserving (fun z : ℝ×ℝ => (z.1,z.1-z.2)) μ₂ μ₂ :=
    (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g:=fun x t : ℝ => x-t) (by fun_prop)
      (Filter.Eventually.of_forall fun x => ((volume : Measure ℝ).measurePreserving_sub_left x).map_eq)
  have hc := hB.comp (hS.comp (hA.comp hS))
  convert hc using 1
  funext z
  ext <;> dsimp [physicalMidpointChartDot,Function.comp_def]
  ring

/-- Actual graph kernel with a further finite upper cutoff. -/
def physicalGraphKernelFiniteDot (f : ℝ → ℝ) (ε H x y : ℝ) : ℂ :=
  if |x-y|<H then physicalGraphKernelDot f ε x y else 0

theorem physicalGraphKernel_measurable_dot (f : ℝ → ℝ) (hf : Continuous f) (ε : ℝ) :
    Measurable (fun z : ℝ×ℝ => physicalGraphKernelDot f ε z.1 z.2) := by
  unfold physicalGraphKernelDot
  apply Measurable.ite
  · exact measurableSet_lt measurable_const ((continuous_fst.sub continuous_snd).abs.measurable)
  · fun_prop
  · exact measurable_const

theorem physicalGraphKernelFinite_measurable_dot (f : ℝ → ℝ) (hf : Continuous f) (ε H : ℝ) :
    Measurable (fun z : ℝ×ℝ => physicalGraphKernelFiniteDot f ε H z.1 z.2) := by
  unfold physicalGraphKernelFiniteDot
  apply Measurable.ite
  · exact measurableSet_lt ((continuous_fst.sub continuous_snd).abs.measurable) measurable_const
  · exact physicalGraphKernel_measurable_dot f hf ε
  · exact measurable_const

/-- Actual absolute kernel bound for every positive lower cutoff. -/
theorem physicalGraphKernel_norm_le_dot (f : ℝ → ℝ) {ε : ℝ} (hε : 0<ε) (x y : ℝ) :
    ‖physicalGraphKernelDot f ε x y‖ ≤ (2*Real.pi*ε)⁻¹ := by
  unfold physicalGraphKernelDot
  split
  · rename_i ht
    have hd : ‖2*(Real.pi:ℂ)*Complex.I*((x-y:ℝ):ℂ)‖ = 2*Real.pi*|x-y| := by
      simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    rw [norm_div,Complex.norm_exp_ofReal_mul_I,hd]
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left ht.le (by positivity))).trans_eq (one_div _)
  · rw [norm_zero]
    positivity

theorem physicalGraphKernelFinite_norm_le_dot (f : ℝ → ℝ) {ε : ℝ}
    (hε : 0<ε) (H x y : ℝ) : ‖physicalGraphKernelFiniteDot f ε H x y‖ ≤ (2*Real.pi*ε)⁻¹ := by
  unfold physicalGraphKernelFiniteDot
  split
  · exact physicalGraphKernel_norm_le_dot f hε x y
  · rw [norm_zero];positivity

/-- Paired kernel integrand in actual output and input coordinates. -/
def graphWavePairDot (K : ℝ → ℝ → ℂ) (u v : 𝓢(ℝ,ℂ)) (z : ℝ×ℝ) : ℂ :=
  K z.1 z.2 * u z.2 * conj (v z.1)

theorem graphWavePair_measurable_dot (K : ℝ→ℝ→ℂ) (u v : 𝓢(ℝ,ℂ))
    (hK : Measurable (fun z : ℝ×ℝ => K z.1 z.2)) :
    Measurable (graphWavePairDot K u v) :=
  (hK.mul (u.continuous.measurable.comp measurable_snd)).mul
    (Complex.continuous_conj.measurable.comp (v.continuous.measurable.comp measurable_fst))

/-- A uniformly bounded measurable kernel is absolutely integrable
against any two actual Schwartz functions, since each is in L¹. -/
theorem graphWavePair_integrable_dot (K : ℝ→ℝ→ℂ) (u v : 𝓢(ℝ,ℂ)) (C : ℝ)
    (hK : Measurable (fun z : ℝ×ℝ => K z.1 z.2))
    (hC : ∀ x y, ‖K x y‖ ≤ C) : Integrable (graphWavePairDot K u v) μ₂ := by
  have hU : Integrable (fun t : ℝ => ‖u t‖) volume := u.integrable.norm
  have hV : Integrable (fun t : ℝ => ‖v t‖) volume := v.integrable.norm
  apply ((hV.mul_prod hU).const_mul C).mono'
    (graphWavePair_measurable_dot K u v hK).aestronglyMeasurable
  filter_upwards with z
  unfold graphWavePairDot
  rw [norm_mul,norm_mul,Complex.norm_conj]
  calc
    _ ≤ (C*‖u z.2‖)*‖v z.1‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC z.1 z.2) (norm_nonneg _))
        (norm_nonneg _)
    _ = _ := by ring

/-- Literal truncated double-kernel pairing. -/
def physicalGraphPairingDot (f : ℝ→ℝ) (ε : ℝ) (u v : 𝓢(ℝ,ℂ)) : ℂ :=
  ∫ z, graphWavePairDot (physicalGraphKernelDot f ε) u v z ∂μ₂

def physicalGraphPairingFiniteDot (f : ℝ→ℝ) (ε H : ℝ) (u v : 𝓢(ℝ,ℂ)) : ℂ :=
  ∫ z, graphWavePairDot (physicalGraphKernelFiniteDot f ε H) u v z ∂μ₂

/-- Removal of the upper truncation, for every fixed positive lower
truncation, as an actual DCT on the physical product space. -/
theorem physicalGraphPairingFinite_tendsto_upper_dot (f : ℝ→ℝ) (hf : Continuous f)
    {ε : ℝ} (hε : 0<ε) (u v : 𝓢(ℝ,ℂ)) :
    Tendsto (fun H => physicalGraphPairingFiniteDot f ε H u v) atTop
      (𝓝 (physicalGraphPairingDot f ε u v)) := by
  unfold physicalGraphPairingFiniteDot physicalGraphPairingDot
  apply tendsto_integral_filter_of_dominated_convergence
    (fun z : ℝ×ℝ => (2*Real.pi*ε)⁻¹*(‖v z.1‖*‖u z.2‖))
  · exact Filter.Eventually.of_forall fun H =>
      (graphWavePair_measurable_dot _ u v (physicalGraphKernelFinite_measurable_dot f hf ε H)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun H => Filter.Eventually.of_forall fun z => by
      rw [graphWavePairDot,norm_mul,norm_mul,Complex.norm_conj]
      calc
        _ ≤ ((2*Real.pi*ε)⁻¹*‖u z.2‖)*‖v z.1‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (physicalGraphKernelFinite_norm_le_dot f hε H z.1 z.2)
              (norm_nonneg _)) (norm_nonneg _)
        _ = _ := by ring
  · exact (v.integrable.norm.mul_prod u.integrable.norm).const_mul _
  · exact Filter.Eventually.of_forall fun z => by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop |z.1-z.2|] with H hH
      simp [graphWavePairDot,physicalGraphKernelFiniteDot,hH]

/-- Re-express the finite pairing as the exact ordinary midpoint/offset
integral; the midpoint chart's Lebesgue determinant is not a premise. -/
theorem physicalGraphPairingFinite_midpoint_dot (f : ℝ→ℝ) (hf : Continuous f)
    {ε : ℝ} (hε : 0<ε) (H : ℝ) (u v : 𝓢(ℝ,ℂ)) :
    physicalGraphPairingFiniteDot f ε H u v =
    ∫ m : ℝ, ∫ t in {t : ℝ | ε < |t| ∧ |t| < H},
      (Complex.exp (((t*f m:ℝ):ℂ)*Complex.I)/(2*(Real.pi:ℂ)*Complex.I*(t:ℂ))) *
        (u (m-t/2) * conj (v (m+t/2))) := by
  let Q := graphWavePairDot (physicalGraphKernelFiniteDot f ε H) u v
  have hQ : Integrable Q μ₂ :=
    graphWavePair_integrable_dot _ u v _ (physicalGraphKernelFinite_measurable_dot f hf ε H)
      (physicalGraphKernelFinite_norm_le_dot f hε H)
  have hComp : Integrable (Q ∘ physicalMidpointChartDot) μ₂ :=
    physicalMidpointChart_measurePreserving_dot.integrable_comp_of_integrable hQ
  unfold physicalGraphPairingFiniteDot
  change (∫ z, Q z ∂μ₂) = _
  rw [← physicalMidpointChart_measurePreserving_dot.integral_comp
    physicalMidpointChartDot.toMeasurableEquiv.measurableEmbedding Q]
  change (∫ z, (Q ∘ physicalMidpointChartDot) z ∂μ₂) = _
  rw [integral_prod (Q ∘ physicalMidpointChartDot) hComp]
  apply integral_congr_ae
  filter_upwards with m
  let S : Set ℝ := {t : ℝ | ε < |t| ∧ |t| < H}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const (continuous_id.abs : Continuous (fun t : ℝ => |t|)).measurable).inter
      (measurableSet_lt (continuous_id.abs : Continuous (fun t : ℝ => |t|)).measurable measurable_const)
  rw [← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards with t
  change graphWavePairDot (physicalGraphKernelFiniteDot f ε H) u v (m+t/2,m-t/2) = _
  unfold graphWavePairDot
  dsimp only
  have h₁ : m+t/2-(m-t/2)=t := by ring
  have h₂ : ((m+t/2)+(m-t/2))/2=m := by ring
  unfold physicalGraphKernelFiniteDot physicalGraphKernelDot
  rw [h₁,h₂]
  by_cases ht₁ : ε < |t| <;> by_cases ht₂ : |t| < H <;>
    simp [S,ht₁,ht₂,Set.indicator,mul_assoc]

#print axioms physicalMidpointChart_measurePreserving_dot
#print axioms physicalGraphKernel_measurable_dot
#print axioms physicalGraphKernelFinite_measurable_dot
#print axioms physicalGraphKernel_norm_le_dot
#print axioms physicalGraphKernelFinite_norm_le_dot
#print axioms graphWavePair_measurable_dot
#print axioms graphWavePair_integrable_dot
#print axioms physicalGraphPairingFinite_tendsto_upper_dot
#print axioms physicalGraphPairingFinite_midpoint_dot
end Wigner.PaperOneTrapasso
