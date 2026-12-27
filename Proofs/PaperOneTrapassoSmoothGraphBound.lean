module
public import PaperOneTrapassoGraphExhaustion
public import PaperOneTrapassoCompactGraphBoundAllCurvature
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

/-!
# Actual smooth convex and concave physical graph Wigner bound

For f:C² convex, use γ=f/(2π). Convex differentiability gives a
monotone derivative, and the actual second derivative is continuous
and nonnegative. The primitive exists by the native FTC theorem.
The compact all-curvature bound (including affine zero curvature)
and exact Schwartz exhaustion give the uniform literal graph
truncation bound. Negating f takes concave graphs to convex ones:
the kernels are negative conjugates, and conjugating both actual
L² tests preserves their energies. Finally the native Prop3.2
limit gives the literal strict-subgraph Wigner bound.
-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set Filter MeasureTheory Wigner.Fock Wigner.NegativeCorrection
open scoped SchwartzMap ComplexConjugate Topology Interval ENNReal

def smoothTruncConstantDot : ℝ := max graphFiniteConstantDot (6/Real.pi)
def smoothSubgraphConstantDot : ℝ := smoothTruncConstantDot+1/2

theorem smoothTruncConstant_nonneg_dot : 0≤smoothTruncConstantDot :=
  graphFiniteConstant_nonneg_dot.trans (le_max_left _ _)

theorem smoothSubgraphConstant_nonneg_dot : 0≤smoothSubgraphConstantDot := by
  unfold smoothSubgraphConstantDot
  linarith [smoothTruncConstant_nonneg_dot]

/-- Exact constant conversion between the actual physical graph
and its frequency convention γ=f/(2π). -/
theorem smoothFrequencyGraph_eq_dot (f : ℝ→ℝ) :
    (fun m=>2*Real.pi*((1/(2*Real.pi))*f m))=f := by
  funext m
  rw [← mul_assoc,one_div,mul_inv_cancel₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero),one_mul]

/-- Actual global twice-differentiable convex graph supplies every
derivative and curvature premise of the finite stopping proof. -/
theorem physicalGraph_smooth_convex_compact_bound_dot (f : ℝ→ℝ)
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ univ f)
    {ε : ℝ} (hε : 0<ε) (A B : ℝ) (hAB : A≤B)
    (u v : ℝ→ℂ) (huM : Measurable u) (hvM : Measurable v)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (huS : ∀ y∉Icc A B,u y=0) (hvS : ∀ x∉Icc A B,v x=0) :
    ‖schurPairDot volume volume (fun z=>physicalGraphKernelDot f ε z.1 z.2) u v‖≤
      smoothTruncConstantDot*(Real.sqrt (∫ x,‖v x‖^2)*Real.sqrt (∫ y,‖u y‖^2)) := by
  let γ : ℝ→ℝ := fun m=>(1/(2*Real.pi))*f m
  let γ' := deriv γ
  let κ := deriv γ'
  let F : ℝ→ℝ := fun x=>∫ a in 0..x,γ a
  have hc : ContDiff ℝ 2 γ := contDiff_const.mul hf
  have hconv' : ConvexOn ℝ univ γ := by
    simpa only [γ,smul_eq_mul] using ConvexOn.smul (by positivity : (0:ℝ)≤1/(2*Real.pi)) hconv
  have hγD : Differentiable ℝ γ := hc.differentiable (by norm_num)
  have hγ'D : Differentiable ℝ γ' := hc.differentiable_deriv_two
  have hD1 : ContDiff ℝ 1 γ' := (show ContDiff ℝ (1+1) γ from hc).deriv'
  have hκ : Continuous κ := hD1.continuous_deriv_one
  have hMono : Monotone γ' := fun x y hxy=>
    hconv'.monotoneOn_deriv (fun t _=>hγD t) (mem_univ x) (mem_univ y) hxy
  have hκ0 : ∀ t,0≤κ t := fun _=>hMono.deriv_nonneg
  have hF : ∀ t,HasDerivAt F (γ t) t := actual_midpoint_primitive_exists_dot γ hc.continuous
  have hγ : ∀ t,HasDerivAt γ (γ' t) t := fun t=>(hγD t).hasDerivAt
  have hγ' : ∀ t,HasDerivAt γ' (κ t) t := fun t=>(hγ'D t).hasDerivAt
  have h := (physicalGraph_compact_curvature_bound_dot F γ γ' κ
    hF hγ hγ' hκ hκ0 hε hAB u v huM hvM hu hv huS hvS).2
  have hx : (fun m=>2*Real.pi*γ m)=f := smoothFrequencyGraph_eq_dot f
  rw [hx] at h
  exact h

/-- Negating the graph is the negative conjugate kernel, exactly
rather than only modulo a principal-value distribution. -/
theorem physicalGraph_neg_conj_dot (f : ℝ→ℝ) (ε x y : ℝ) :
    physicalGraphKernelDot (fun t=>-f t) ε x y= -conj (physicalGraphKernelDot f ε x y) := by
  unfold physicalGraphKernelDot
  by_cases h : ε < |x-y|
  · rw [ite_eq_left h,ite_eq_left h]
    simp only [map_div₀,← Complex.exp_conj,map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
    have hPhase : ((((x-y)*(-f ((x+y)/2)):ℝ):ℂ)*Complex.I)=
        ((((x-y)*f ((x+y)/2):ℝ):ℂ)*(-Complex.I)) := by push_cast; ring
    have hD : 2*(Real.pi:ℂ)*(-Complex.I)*((x-y:ℝ):ℂ)=
        -(2*(Real.pi:ℂ)*Complex.I*((x-y:ℝ):ℂ)) := by ring
    rw [hPhase,hD,div_neg,neg_neg]
  · simp [h]

/-- Same two conjugated tests, same two actual L² energies. -/
theorem physicalGraph_pair_neg_conj_dot (f : ℝ→ℝ) (ε : ℝ) (u v : ℝ→ℂ) :
    schurPairDot volume volume (fun z=>physicalGraphKernelDot f ε z.1 z.2) u v=
      -conj (schurPairDot volume volume (fun z=>physicalGraphKernelDot (fun t=>-f t) ε z.1 z.2)
        (fun y=>conj (u y)) (fun x=>conj (v x))) := by
  unfold schurPairDot
  rw [← integral_conj,← integral_neg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z=>by
    dsimp only
    rw [physicalGraph_neg_conj_dot]
    simp only [map_mul,map_neg,Complex.conj_conj]
    ring

theorem physicalGraph_smooth_concave_compact_bound_dot (f : ℝ→ℝ)
    (hf : ContDiff ℝ 2 f) (hconc : ConcaveOn ℝ univ f)
    {ε : ℝ} (hε : 0<ε) (A B : ℝ) (hAB : A≤B)
    (u v : ℝ→ℂ) (huM : Measurable u) (hvM : Measurable v)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (huS : ∀ y∉Icc A B,u y=0) (hvS : ∀ x∉Icc A B,v x=0) :
    ‖schurPairDot volume volume (fun z=>physicalGraphKernelDot f ε z.1 z.2) u v‖≤
      smoothTruncConstantDot*(Real.sqrt (∫ x,‖v x‖^2)*Real.sqrt (∫ y,‖u y‖^2)) := by
  let U := fun x=>conj (u x)
  let V := fun x=>conj (v x)
  have hUM : Measurable U := Complex.continuous_conj.measurable.comp huM
  have hVM : Measurable V := Complex.continuous_conj.measurable.comp hvM
  have hU : MemLp U 2 volume := hu.congr_norm hUM.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x=>(Complex.norm_conj (u x)).symm)
  have hV : MemLp V 2 volume := hv.congr_norm hVM.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x=>(Complex.norm_conj (v x)).symm)
  have hUS : ∀ y∉Icc A B,U y=0 := by intro y hy; simp [U,huS y hy]
  have hVS : ∀ x∉Icc A B,V x=0 := by intro x hx; simp [V,hvS x hx]
  have h := physicalGraph_smooth_convex_compact_bound_dot (fun t=>-f t) hf.neg hconc.neg
    hε A B hAB U V hUM hVM hU hV hUS hVS
  rw [physicalGraph_pair_neg_conj_dot,norm_neg,Complex.norm_conj]
  simpa only [U,V,Complex.norm_conj] using h

/-- Actual smooth graph uniform truncated pairing, for either
convex or concave orientation and every positive lower cutoff. -/
theorem physicalGraph_smooth_truncation_bound_dot (f : ℝ→ℝ)
    (hf : ContDiff ℝ 2 f) (h : ConvexOn ℝ univ f ∨ ConcaveOn ℝ univ f)
    {ε : ℝ} (hε : 0<ε) (u v : 𝓢(ℝ,ℂ)) :
    ‖physicalGraphPairingDot f ε u v‖≤
      smoothTruncConstantDot*(‖v.toLp 2 (volume : Measure ℝ)‖*‖u.toLp 2 (volume : Measure ℝ)‖) := by
  apply physicalGraph_bound_of_compact_dot f hf.continuous hε smoothTruncConstant_nonneg_dot _ u v
  rcases h with hc|hc
  · exact physicalGraph_smooth_convex_compact_bound_dot f hf hc hε
  · exact physicalGraph_smooth_concave_compact_bound_dot f hf hc hε

/-- Literal physical strict-subgraph Wigner form on every smooth
convex or concave graph, with one absolute numerical constant. -/
theorem physicalWigner_smooth_subgraph_pair_bound_dot (f : ℝ→ℝ)
    (hf : ContDiff ℝ 2 f) (h : ConvexOn ℝ univ f ∨ ConcaveOn ℝ univ f)
    (u v : 𝓢(ℝ,ℂ)) :
    ‖∫ z in {z : ℂ | z.im<f z.re},
      wignerLp 1 (u.toLp 2 (volume : Measure ℝ)) (v.toLp 2 (volume : Measure ℝ)) z‖≤
      smoothSubgraphConstantDot*(‖v.toLp 2 (volume : Measure ℝ)‖*‖u.toLp 2 (volume : Measure ℝ)‖) := by
  rw [← subgraphForm_apply]
  exact physicalSubgraph_bound_of_truncation_dot f hf.continuous
    (fun ε hε u v=>physicalGraph_smooth_truncation_bound_dot f hf h hε u v) u v

/-- Exact diagonal input used by the independent convex smoothing
and arbitrary convex region exhaustion bridge. -/
theorem physicalWigner_smooth_subgraph_diagonal_bound_dot (f : ℝ→ℝ)
    (hf : ContDiff ℝ 2 f) (h : ConvexOn ℝ univ f ∨ ConcaveOn ℝ univ f)
    (u : 𝓢(ℝ,ℂ)) :
    ‖∫ z in {z : ℂ | z.im<f z.re},
      wignerLp 1 (u.toLp 2 (volume : Measure ℝ)) (u.toLp 2 (volume : Measure ℝ)) z‖≤
      smoothSubgraphConstantDot*‖u.toLp 2 (volume : Measure ℝ)‖^2 := by
  simpa only [pow_two] using physicalWigner_smooth_subgraph_pair_bound_dot f hf h u u

#print axioms smoothTruncConstant_nonneg_dot
#print axioms smoothSubgraphConstant_nonneg_dot
#print axioms smoothFrequencyGraph_eq_dot
#print axioms physicalGraph_smooth_convex_compact_bound_dot
#print axioms physicalGraph_neg_conj_dot
#print axioms physicalGraph_pair_neg_conj_dot
#print axioms physicalGraph_smooth_concave_compact_bound_dot
#print axioms physicalGraph_smooth_truncation_bound_dot
#print axioms physicalWigner_smooth_subgraph_pair_bound_dot
#print axioms physicalWigner_smooth_subgraph_diagonal_bound_dot
end Wigner.PaperOneTrapasso
