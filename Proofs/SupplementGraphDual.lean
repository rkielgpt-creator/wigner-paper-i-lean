module
public import SupplementGraphUniqueness

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

theorem dual_entire {f : ℂ → PhysicalH d} (hf : Differentiable ℂ f) :
    Differentiable ℂ (fun z => innerSL ℂ (f (conj z))) := by
  intro z
  have ht : Tendsto (conj : ℂ → ℂ) (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (continuous_conj.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ))
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa using hr
  have hd := (hasDerivAt_iff_tendsto_slope_zero.mp (hf (conj z)).hasDerivAt).comp ht
  have he := ((innerSL ℂ (E := PhysicalH d)).continuous.tendsto _).comp hd
  refine HasDerivAt.differentiableAt (f' := innerSL ℂ (deriv f (conj z))) ?_
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply he.congr'
  apply Eventually.of_forall
  intro t
  simp only [Function.comp_apply,ContinuousLinearMap.map_smulₛₗ,map_inv₀,
    starRingEnd_self_apply,map_sub,map_add]

def matrixElement (U : Lift d) (z w : Params d) := ⟪packetLp w,U (packetLp z)⟫

theorem matrixElement_entire (U : Lift d) : EntireForm (matrixElement U) := by
  intro a b c e
  have hf := dual_entire (entire_packet (u := fun z : ℂ => c + z • e) (by fun_prop))
  have hg := U.toContinuousLinearEquiv.differentiable.comp
    (entire_packet (u := fun z : ℂ => a + z • b) (by fun_prop))
  exact hf.clm_apply hg

theorem EntireForm.scale {F : Params d → Params d → ℂ} (h : EntireForm F) (k : ℂ) :
    EntireForm (fun z w => k * F z w) := fun a b c e => (h a b c e).const_mul _

def coherent (s : Phase d) := displace s (packetLp 0)

theorem coherent_packet (s : Phase d) :
    coherent s = Complex.exp (-(lengthSq s:ℂ)) • packetLp (param s) := by
  have h := displace_packet s 1 0
  rw [one_smul] at h
  rw [coherent,h,trail]
  congr 1
  · congr 1
    rw [length_sum,exponent,ofReal_sum,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [param,classicalParam]
    ring_nf
    rw [I_sq]
    ring
  · congr 1
    funext i
    simp [affine]

#print axioms matrixElement_entire
#print axioms coherent_packet
end Flandrin.Graph
