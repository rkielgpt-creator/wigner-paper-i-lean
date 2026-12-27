module
public import WignerOpposingTubeExponentialSpectrumDot
public import Mathlib.MeasureTheory.Integral.PeakFunction
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

/-! Strong completeness of the actual S³ zonal projections, without a
general unproved harmonic decomposition. The explicit nonnegative
polynomial peak is a probability approximate identity at every point. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Filter MeasureTheory Set Metric Polynomial
open scoped BigOperators InnerProductSpace Topology ENNReal ComplexConjugate

instance : Measure.IsOpenPosMeasure tubeSphereProb := by
  unfold tubeSphereProb tubeSphereArea
  apply Measure.isOpenPosMeasure_smul
  exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)

def angularPeakBase (x y:TubeSphere) : ℝ :=
  (1+⟪(x:TubeE4),(y:TubeE4)⟫_ℝ)/2

theorem angularPeakBase_continuous (x:TubeSphere) : Continuous (angularPeakBase x) := by
  unfold angularPeakBase
  exact (continuous_const.add (continuous_inner.comp
    (continuous_const.prodMk continuous_subtypeVal))).div_const _

theorem angularPeakBase_nonneg (x y:TubeSphere) : 0≤angularPeakBase x y := by
  have h:=abs_real_inner_le_norm (x:TubeE4) (y:TubeE4)
  rw [mem_sphere_zero_iff_norm.mp x.property,mem_sphere_zero_iff_norm.mp y.property,one_mul] at h
  unfold angularPeakBase
  linarith [(abs_le.mp h).1]

theorem angularPeakBase_self (x:TubeSphere) : angularPeakBase x x=1 := by
  unfold angularPeakBase
  rw [real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp x.property]
  norm_num

theorem angularPeakBase_unique_max (x y:TubeSphere) (hne:y≠x) :
    angularPeakBase x y<angularPeakBase x x := by
  have hn:(x:TubeE4)≠(y:TubeE4) := fun h=>hne (Subtype.ext h.symm)
  have hp:0<‖(x:TubeE4)-(y:TubeE4)‖^2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
  rw [norm_sub_sq_real,mem_sphere_zero_iff_norm.mp x.property,
    mem_sphere_zero_iff_norm.mp y.property] at hp
  rw [angularPeakBase_self]
  unfold angularPeakBase
  nlinarith

theorem angularPeakBase_symm (x y:TubeSphere) : angularPeakBase x y=angularPeakBase y x := by
  unfold angularPeakBase
  rw [real_inner_comm (x:TubeE4)]

def angularPeakMass (n:ℕ) (x:TubeSphere) : ℝ :=
  ∫ y,angularPeakBase x y ^n ∂tubeSphereProb

theorem angularPeakMass_pos (n:ℕ) (x:TubeSphere) : 0<angularPeakMass n x := by
  unfold angularPeakMass
  apply integral_pos_of_integrable_nonneg_ne_zero (x:=x)
    ((angularPeakBase_continuous x).pow n)
    (((angularPeakBase_continuous x).pow n).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  · intro y
    exact pow_nonneg (angularPeakBase_nonneg x y) _
  · change angularPeakBase x x ^ n ≠ 0
    rw [angularPeakBase_self,one_pow]
    norm_num

theorem angularPeakMass_constant (n:ℕ) (x:TubeSphere) :
    angularPeakMass n x=angularPeakMass n tubePole := by
  let L:=tubeHouseholder (x:TubeE4) tubeE0
  have hL:L (x:TubeE4)=tubeE0:=
    tubeHouseholder_moves ((mem_sphere_zero_iff_norm.mp x.property).trans tubeE0_norm.symm)
  have he (y:TubeSphere):
      angularPeakBase tubePole (tubeSphereEquiv L y)=angularPeakBase x y := by
    unfold angularPeakBase
    change (1+⟪tubeE0,L (y:TubeE4)⟫_ℝ)/2=_
    rw [←hL,L.inner_map_map]
  have hi:=tubeSphere_integral_invariant L volume (LinearIsometryEquiv.measurePreserving L)
    (fun y:TubeSphere=>angularPeakBase tubePole y ^n)
  simp_rw [he] at hi
  unfold angularPeakMass tubeSphereProb tubeSphereArea
  simp_rw [integral_smul_measure]
  rw [hi]

def angularPeakPolynomial (n:ℕ) : ℂ[X] :=
  Polynomial.C (((angularPeakMass n tubePole)⁻¹:ℝ):ℂ) *
    (Polynomial.C (1/2:ℂ)*(1+Polynomial.X))^n

theorem angularPeakPolynomialKernel_apply (n:ℕ) (x y:TubeSphere) :
    angularPolynomialKernel (angularPeakPolynomial n) (y,x)=
      (((angularPeakMass n x)⁻¹*angularPeakBase x y^n:ℝ):ℂ) := by
  rw [angularPolynomialKernel_apply]
  unfold angularPeakPolynomial
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
    Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X]
  rw [angularPeakMass_constant n x]
  unfold angularPeakBase
  rw [real_inner_comm (x:TubeE4) (y:TubeE4)]
  push_cast
  ring

def angularPeakRepresentative (n:ℕ) (g:C(TubeSphere,ℂ)) : C(TubeSphere,ℂ) :=
  kernelToC tubeSphereProb (angularPolynomialKernel (angularPeakPolynomial n))
    (ContinuousMap.toLp 2 tubeSphereProb ℂ g)

theorem angularPeakRepresentative_apply (n:ℕ) (g:C(TubeSphere,ℂ)) (x:TubeSphere) :
    angularPeakRepresentative n g x=
      (angularPeakMass n x)⁻¹ •
        ∫ y,angularPeakBase x y^n • g y ∂tubeSphereProb := by
  unfold angularPeakRepresentative
  rw [kernelToC_apply,←integral_smul]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) tubeSphereProb g] with y hy
  rw [hy,angularPeakPolynomialKernel_apply,smul_smul,Complex.real_smul]
  ring

theorem angularPeakRepresentative_bound (n:ℕ) (g:C(TubeSphere,ℂ)) (x:TubeSphere) :
    ‖angularPeakRepresentative n g x‖≤‖g‖ := by
  rw [angularPeakRepresentative_apply,norm_smul,Real.norm_of_nonneg (by
    exact inv_nonneg.mpr (angularPeakMass_pos n x).le)]
  have hInt:Integrable (fun y=>angularPeakBase x y^n*‖g‖) tubeSphereProb :=
    (((angularPeakBase_continuous x).pow n).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnorm:‖∫ y,angularPeakBase x y^n • g y ∂tubeSphereProb‖≤
      ∫ y,angularPeakBase x y^n*‖g‖ ∂tubeSphereProb := by
    apply norm_integral_le_of_norm_le hInt
    exact Filter.Eventually.of_forall (fun y=>by
      rw [norm_smul,Real.norm_of_nonneg (pow_nonneg (angularPeakBase_nonneg x y) _)]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm g y)
        (pow_nonneg (angularPeakBase_nonneg x y) _))
  calc
    _≤(angularPeakMass n x)⁻¹*
        (∫ y,angularPeakBase x y^n*‖g‖ ∂tubeSphereProb):=
      mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr (angularPeakMass_pos n x).le)
    _=‖g‖ := by
      rw [integral_mul_const,←angularPeakMass,←mul_assoc,
        inv_mul_cancel₀ (angularPeakMass_pos n x).ne',one_mul]

theorem angularPeakRepresentative_pointwise (g:C(TubeSphere,ℂ)) (x:TubeSphere) :
    Tendsto (fun n=>angularPeakRepresentative n g x) atTop (𝓝 (g x)) := by
  have ht:=tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
    (μ:=tubeSphereProb) (s:=univ) (x₀:=x) (c:=angularPeakBase x) (g:=(g:TubeSphere→ℂ))
    isCompact_univ (angularPeakBase_continuous x).continuousOn
    (fun y _ hy=>angularPeakBase_unique_max x y hy)
    (fun y _=>angularPeakBase_nonneg x y)
    (by rw [angularPeakBase_self]; norm_num)
    (by simp) g.continuous.continuousOn
  simpa only [Measure.restrict_univ,angularPeakMass,angularPeakRepresentative_apply] using ht

theorem angularPeakOperator_toLp (n:ℕ) (g:C(TubeSphere,ℂ)) :
    angularKernelOperatorCLM (angularPolynomialKernel (angularPeakPolynomial n))
        (ContinuousMap.toLp 2 tubeSphereProb ℂ g)=
      ContinuousMap.toLp 2 tubeSphereProb ℂ (angularPeakRepresentative n g) := rfl

theorem tubeContinuous_toLp_norm_sq (g:C(TubeSphere,ℂ)) :
    ‖ContinuousMap.toLp 2 tubeSphereProb ℂ g‖^2=
      ∫ x,‖g x‖^2 ∂tubeSphereProb := by
  have h:=ContinuousMap.inner_toLp tubeSphereProb g g
  rw [inner_self_eq_norm_sq_to_K] at h
  simp_rw [Complex.mul_conj',←Complex.ofReal_pow,integral_complex_ofReal] at h
  apply Complex.ofReal_injective
  push_cast
  exact h

theorem angularPeakOperator_strong_continuous (g:C(TubeSphere,ℂ)) :
    Tendsto (fun n=>angularKernelOperatorCLM (angularPolynomialKernel (angularPeakPolynomial n))
        (ContinuousMap.toLp 2 tubeSphereProb ℂ g))
      atTop (𝓝 (ContinuousMap.toLp 2 tubeSphereProb ℂ g)) := by
  let G:=fun n=>angularPeakRepresentative n g-g
  have hInt:Tendsto (fun n=>∫ x,‖G n x‖^2 ∂tubeSphereProb) atTop (𝓝 0) := by
    have h:=tendsto_integral_of_dominated_convergence
      (μ:=tubeSphereProb) (F:=fun n x=>‖G n x‖^2) (f:=fun _=>0)
      (fun _=>(2*‖g‖)^2)
      (fun n=>(((G n).continuous.norm).pow 2).aestronglyMeasurable)
      (integrable_const _)
      (fun n=>Filter.Eventually.of_forall fun x=>by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        change ‖angularPeakRepresentative n g x-g x‖≤_
        calc
          _≤‖angularPeakRepresentative n g x‖+‖g x‖:=norm_sub_le _ _
          _≤‖g‖+‖g‖:=add_le_add (angularPeakRepresentative_bound n g x)
            (ContinuousMap.norm_coe_le_norm g x)
          _=_:=by ring)
      (Filter.Eventually.of_forall fun x=>by
        have ht: Tendsto (fun n=>angularPeakRepresentative n g x-g x) atTop (𝓝 0) := by
          simpa using (angularPeakRepresentative_pointwise g x).sub
            (tendsto_const_nhds:Tendsto (fun _ : ℕ=>g x) atTop (𝓝 (g x)))
        simpa [G] using (ht.norm.pow 2))
    simpa using h
  have hs:Tendsto
      (fun n=>‖angularKernelOperatorCLM (angularPolynomialKernel (angularPeakPolynomial n))
          (ContinuousMap.toLp 2 tubeSphereProb ℂ g)-ContinuousMap.toLp 2 tubeSphereProb ℂ g‖^2)
      atTop (𝓝 0) := by
    simpa only [angularPeakOperator_toLp,←map_sub,tubeContinuous_toLp_norm_sq,G] using hInt
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [(tendsto_order.1 hs).2 (ε^2) (sq_pos_of_pos hε)] with n hn
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hn

#print axioms angularPeakBase_unique_max
#print axioms angularPeakMass_constant
#print axioms angularPeakRepresentative_pointwise
#print axioms angularPeakOperator_strong_continuous
end Wigner.Opposing.Tube
