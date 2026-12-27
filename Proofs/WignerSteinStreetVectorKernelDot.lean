module
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section
/-! A parameter-integrated contractive Hilbert action. The integral is
taken vectorwise, never as a Bochner integral in operator norm.
Composition is genuine product-measure Fubini; adjoint conjugates the
profile and takes the pointwise adjoint. These lemmas are independent
of any particular Lie algebra, dimension, or scalar Radon estimate. -/
noncomputable section
namespace WignerPaperISteinStreet
open MeasureTheory Filter Complex
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {P Q H : Type*} [MeasurableSpace P] [MeasurableSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {μ : Measure P} {ν : Measure Q}

structure VectorKernelDot (μ : Measure P) (H : Type*)
    [NormedAddCommGroup H] [NormedSpace ℂ H] where
  weight : P→ℂ
  action : P→H→L[ℂ]H
  integrable_weight : Integrable weight μ
  stronglyMeasurable_apply : ∀ x : H,AEStronglyMeasurable (fun p=>action p x) μ
  contractive : ∀ p x,‖action p x‖≤‖x‖

theorem vectorKernelIntegrable_dot (K : VectorKernelDot μ H) (x : H) :
    Integrable (fun p=>K.weight p • K.action p x) μ := by
  apply (K.integrable_weight.norm.mul_const ‖x‖).mono'
    (K.integrable_weight.aestronglyMeasurable.smul (K.stronglyMeasurable_apply x))
  filter_upwards with p
  change ‖K.weight p • K.action p x‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (K.contractive p x) (norm_nonneg _)

theorem vectorKernelIntegral_bound_dot (K : VectorKernelDot μ H) (x : H) :
    ‖∫ p,K.weight p • K.action p x ∂μ‖≤(∫ p,‖K.weight p‖ ∂μ)*‖x‖ := by
  calc
    _≤∫ p,‖K.weight p‖*‖x‖ ∂μ := by
      apply norm_integral_le_of_norm_le (K.integrable_weight.norm.mul_const ‖x‖)
      filter_upwards with p
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (K.contractive p x) (norm_nonneg _)
    _=_ := integral_mul_const _ _

def vectorKernelLinearDot (K : VectorKernelDot μ H) : H→ₗ[ℂ]H where
  toFun x := ∫ p,K.weight p • K.action p x ∂μ
  map_add' x y := by
    simp only [map_add,smul_add]
    exact integral_add (vectorKernelIntegrable_dot K x) (vectorKernelIntegrable_dot K y)
  map_smul' c x := by
    simp only [map_smul]
    simp_rw [smul_comm (K.weight _) c]
    exact integral_smul c _

def integratedKernelDot (K : VectorKernelDot μ H) : H→L[ℂ]H :=
  (vectorKernelLinearDot K).mkContinuous (∫ p,‖K.weight p‖ ∂μ)
    (vectorKernelIntegral_bound_dot K)

theorem integratedKernel_apply_dot (K : VectorKernelDot μ H) (x : H) :
    integratedKernelDot K x=∫ p,K.weight p • K.action p x ∂μ := rfl

theorem integratedKernel_norm_bound_dot (K : VectorKernelDot μ H) :
    ‖integratedKernelDot K‖≤∫ p,‖K.weight p‖ ∂μ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg (fun _=>norm_nonneg _))
  exact vectorKernelIntegral_bound_dot K

theorem integratedKernel_inner_dot (K : VectorKernelDot μ H) (v x : H) :
    ⟪v,integratedKernelDot K x⟫_ℂ=
      ∫ p,K.weight p * ⟪v,K.action p x⟫_ℂ ∂μ := by
  rw [integratedKernel_apply_dot]
  change (innerSL ℂ v) (∫ p,K.weight p • K.action p x ∂μ)=_
  rw [←(innerSL ℂ v).integral_comp_comm (vectorKernelIntegrable_dot K x)]
  simp only [innerSL_apply_apply,inner_smul_right]

/-- Joint evaluation follows from genuine strong continuity and a
uniform contraction bound. No operator-norm topology is imposed. -/
theorem contractiveFamily_continuous_eval_dot {T : Type*} [TopologicalSpace T]
    (U : T→H→L[ℂ]H) (hU : ∀ x,Continuous (fun p=>U p x))
    (hC : ∀ p x,‖U p x‖≤‖x‖) :
    Continuous (fun p : T×H=>U p.1 p.2) := by
  apply continuous_prod_of_continuous_lipschitzWith' _ 1
  · intro p
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_eq_norm,map_sub,NNReal.coe_one,one_mul] using hC p (x-y)
  · exact hU

def vectorKernelAdjointDot (K : VectorKernelDot μ H)
    (hM : ∀ x : H,AEStronglyMeasurable (fun p=>(K.action p).adjoint x) μ)
    (hC : ∀ p x,‖(K.action p).adjoint x‖≤‖x‖) : VectorKernelDot μ H where
  weight p:=conj (K.weight p)
  action p:=(K.action p).adjoint
  integrable_weight := Complex.conjCLE.toContinuousLinearMap.integrable_comp K.integrable_weight
  stronglyMeasurable_apply := hM
  contractive := hC

theorem integratedKernel_adjoint_dot (K : VectorKernelDot μ H)
    (hM : ∀ x : H,AEStronglyMeasurable (fun p=>(K.action p).adjoint x) μ)
    (hC : ∀ p x,‖(K.action p).adjoint x‖≤‖x‖) :
    (integratedKernelDot K).adjoint=integratedKernelDot (vectorKernelAdjointDot K hM hC) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro v
  calc
    _=⟪integratedKernelDot K v,x⟫_ℂ := ContinuousLinearMap.adjoint_inner_right _ _ _
    _=conj (⟪x,integratedKernelDot K v⟫_ℂ) := (inner_conj_symm _ _).symm
    _=conj (∫ p,K.weight p*⟪x,K.action p v⟫_ℂ ∂μ) := by rw [integratedKernel_inner_dot]
    _=∫ p,conj (K.weight p*⟪x,K.action p v⟫_ℂ) ∂μ := integral_conj.symm
    _=∫ p,conj (K.weight p)*⟪v,(K.action p).adjoint x⟫_ℂ ∂μ := by
      apply integral_congr_ae
      filter_upwards with p
      rw [map_mul,inner_conj_symm,ContinuousLinearMap.adjoint_inner_right]
    _=_ := (integratedKernel_inner_dot (vectorKernelAdjointDot K hM hC) v x).symm

/-- All that composition requires analytically is actual joint strong
measurability. For continuous finite-dimensional parameter maps and
strongly continuous contractions it follows from the lemma above. -/
def vectorKernelProdDot (K : VectorKernelDot μ H) (L : VectorKernelDot ν H)
    (hM : ∀ x : H,AEStronglyMeasurable
      (fun p : P×Q=>K.action p.1 (L.action p.2 x)) (μ.prod ν)) :
    VectorKernelDot (μ.prod ν) H where
  weight p:=K.weight p.1*L.weight p.2
  action p:=(K.action p.1).comp (L.action p.2)
  integrable_weight:=K.integrable_weight.mul_prod L.integrable_weight
  stronglyMeasurable_apply:=hM
  contractive p x:=(K.contractive _ _).trans (L.contractive _ _)

theorem integratedKernel_prod_dot [SFinite μ] [SFinite ν]
    (K : VectorKernelDot μ H) (L : VectorKernelDot ν H)
    (hM : ∀ x : H,AEStronglyMeasurable
      (fun p : P×Q=>K.action p.1 (L.action p.2 x)) (μ.prod ν)) :
    integratedKernelDot (vectorKernelProdDot K L hM)=
      (integratedKernelDot K).comp (integratedKernelDot L) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [integratedKernel_apply_dot,ContinuousLinearMap.comp_apply,integratedKernel_apply_dot,
    integratedKernel_apply_dot]
  rw [integral_prod _ (vectorKernelIntegrable_dot (vectorKernelProdDot K L hM) x)]
  apply integral_congr_ae
  filter_upwards with p
  rw [←(K.action p).integral_comp_comm (vectorKernelIntegrable_dot L x),←integral_smul]
  apply integral_congr_ae
  filter_upwards with q
  simp [vectorKernelProdDot,mul_smul,map_smul]

/-- The actual scalar matrix coefficient is integrated against the
product of both weights in the correct order. Iterating this identity
produces the full positive norm-power word without any operator-valued
Bochner integral. -/
theorem integratedKernel_prod_inner_dot [SFinite μ] [SFinite ν]
    (K : VectorKernelDot μ H) (L : VectorKernelDot ν H)
    (hM : ∀ x : H,AEStronglyMeasurable
      (fun p : P×Q=>K.action p.1 (L.action p.2 x)) (μ.prod ν))
    (v x : H) :
    ⟪v,integratedKernelDot K (integratedKernelDot L x)⟫_ℂ=
      ∫ p : P×Q,(K.weight p.1*L.weight p.2)*
        ⟪v,K.action p.1 (L.action p.2 x)⟫_ℂ ∂μ.prod ν := by
  rw [←ContinuousLinearMap.comp_apply,←integratedKernel_prod_dot K L hM,
    integratedKernel_inner_dot]
  rfl

#print axioms vectorKernelIntegrable_dot
#print axioms vectorKernelIntegral_bound_dot
#print axioms integratedKernel_inner_dot
#print axioms contractiveFamily_continuous_eval_dot
#print axioms integratedKernel_adjoint_dot
#print axioms integratedKernel_prod_dot
#print axioms integratedKernel_prod_inner_dot
end WignerPaperISteinStreet
