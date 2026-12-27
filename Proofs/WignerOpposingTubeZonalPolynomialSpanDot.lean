module
public import WignerOpposingTubeZonalFiniteDot
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Normed.Algebra.Exponential

@[expose] public section

/-! Actual polynomial spanning of the normalized zonal S³ kernels.
This is a finite algebraic identity, not a harmonic-completeness
assumption. The operator-valued map is bounded in the uniform norm. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Polynomial Filter MeasureTheory
open scoped InnerProductSpace BigOperators Topology

def angularDotKernel : Kernel TubeSphere :=
  ⟨fun xy => (⟪(xy.1:TubeE4),(xy.2:TubeE4)⟫_ℝ:ℂ),by
    exact Complex.continuous_ofReal.comp (continuous_inner.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)))⟩

def angularZonalPolynomial (n : ℕ) : ℂ[X] :=
  Polynomial.C (n+1:ℂ)*Polynomial.Chebyshev.U ℂ (n:ℤ)

def angularZonalSequence : Polynomial.Sequence ℂ where
  elems' := angularZonalPolynomial
  degree_eq' n := by
    unfold angularZonalPolynomial
    have hn : (n+1:ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [Polynomial.degree_C_mul hn,
      Polynomial.Chebyshev.degree_U_natCast]

theorem angularZonalSequence_lead_unit (n : ℕ) :
    IsUnit (angularZonalSequence n).leadingCoeff :=
  isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr
    (angularZonalSequence.ne_zero n))

def angularZonalBasis : Module.Basis ℕ ℂ ℂ[X] :=
  angularZonalSequence.basis angularZonalSequence_lead_unit

theorem angularZonalBasis_apply (n : ℕ) :
    angularZonalBasis n=angularZonalPolynomial n :=
  angularZonalSequence.basis_eq_self _ n

def angularPolynomialCoordinates (p : ℂ[X]) : ℕ→₀ℂ :=
  angularZonalBasis.repr p

theorem angularPolynomialCoordinates_sum (p : ℂ[X]) :
    ∑ n∈(angularPolynomialCoordinates p).support,
        angularPolynomialCoordinates p n • angularZonalPolynomial n=p := by
  have h:=angularZonalBasis.linearCombination_repr p
  simpa only [Finsupp.linearCombination_apply,Finsupp.sum,
    angularPolynomialCoordinates,angularZonalBasis_apply] using h

def angularPolynomialKernel (p : ℂ[X]) : Kernel TubeSphere :=
  Polynomial.aeval angularDotKernel p

theorem angularPolynomialKernel_apply (p : ℂ[X]) (xy : TubeSphere×TubeSphere) :
    angularPolynomialKernel p xy=p.eval (⟪(xy.1:TubeE4),(xy.2:TubeE4)⟫_ℝ:ℂ) := by
  let ev := ContinuousMap.evalAlgHom ℂ ℂ xy
  have h:=congrArg (fun A : ℂ[X]→ₐ[ℂ]ℂ=>A p)
    (Polynomial.aeval_algHom ev angularDotKernel)
  change p.eval (angularDotKernel xy)=angularPolynomialKernel p xy at h
  exact h.symm

theorem angularPolynomialKernel_zonal (n : ℕ) :
    angularPolynomialKernel (angularZonalPolynomial n)=angularZonalKernel n := by
  ext xy
  rw [angularPolynomialKernel_apply]
  unfold angularZonalPolynomial
  rw [Polynomial.eval_mul,Polynomial.eval_C]
  have h:=Polynomial.Chebyshev.algebraMap_eval_U (R:=ℝ) (R':=ℂ)
    ⟪(xy.1:TubeE4),(xy.2:TubeE4)⟫_ℝ (n:ℤ)
  change (zonalU n ⟪(xy.1:TubeE4),(xy.2:TubeE4)⟫_ℝ:ℂ)=
    (Polynomial.Chebyshev.U ℂ (n:ℤ)).eval (⟪(xy.1:TubeE4),(xy.2:TubeE4)⟫_ℝ:ℂ) at h
  rw [←h]
  change (n+1:ℂ)*(zonalU n ⟪(xy.1:TubeE4),(xy.2:TubeE4)⟫_ℝ:ℂ)=
    (zonalProjectionKernel n xy.1 xy.2:ℂ)
  unfold zonalProjectionKernel
  push_cast
  rfl

theorem angularPolynomialKernel_expansion (p : ℂ[X]) :
    angularPolynomialKernel p=
      ∑ n∈(angularPolynomialCoordinates p).support,
        angularPolynomialCoordinates p n • angularZonalKernel n := by
  have h:=congrArg (Polynomial.aeval angularDotKernel)
    (angularPolynomialCoordinates_sum p)
  simp only [map_sum,map_smul] at h
  change (∑ n∈(angularPolynomialCoordinates p).support,
    angularPolynomialCoordinates p n • angularPolynomialKernel (angularZonalPolynomial n))=
    angularPolynomialKernel p at h
  simp_rw [angularPolynomialKernel_zonal] at h
  exact h.symm

def angularKernelOperatorCLM : Kernel TubeSphere→L[ℂ](TubeAngularL2→L[ℂ]TubeAngularL2) :=
  ({ toFun:=angularKernelOp tubeSphereProb
     map_add':=angularKernelOp_add tubeSphereProb
     map_smul':=angularKernelOp_smul tubeSphereProb } : Kernel TubeSphere→ₗ[ℂ]_) |>.mkContinuous 1
       (fun K=>by simpa using angularKernelOp_norm tubeSphereProb K)

theorem angularKernelOperatorCLM_apply (K : Kernel TubeSphere) :
    angularKernelOperatorCLM K=angularKernelOp tubeSphereProb K := rfl

theorem angularPolynomialKernel_operator (p : ℂ[X]) :
    angularKernelOperatorCLM (angularPolynomialKernel p)=
      angularFiniteDiagonal (angularPolynomialCoordinates p).support
        (angularPolynomialCoordinates p) := by
  rw [angularPolynomialKernel_expansion,map_sum]
  simp only [map_smul,angularKernelOperatorCLM_apply,angularFiniteDiagonal,angularZonalProj]

def angularExponentialKernel (w : ℂ) : Kernel TubeSphere :=
  ⟨fun xy=>Complex.exp (w*angularDotKernel xy),by fun_prop⟩

def angularExponentialTaylor (w : ℂ) (N : ℕ) : ℂ[X] :=
  ∑ k∈Finset.range N, (k.factorial:ℂ)⁻¹ • (Polynomial.C w*Polynomial.X)^k

theorem angularExponentialTaylor_tendsto (w : ℂ) :
    Tendsto (fun N=>angularPolynomialKernel (angularExponentialTaylor w N))
       atTop (𝓝 (angularExponentialKernel w)) := by
  let x:Kernel TubeSphere:=w • angularDotKernel
  have hx:(NormedSpace.exp x)=angularExponentialKernel w := by
    ext xy
    let ev := ContinuousMap.evalAlgHom ℂ ℂ xy
    have h:=NormedSpace.map_exp ev (continuous_eval_const xy) x
    change (NormedSpace.exp x) xy=NormedSpace.exp (x xy) at h
    rw [h,←Complex.exp_eq_exp_ℂ]
    rfl
  have h:HasSum (fun k:ℕ=>(k.factorial:ℂ)⁻¹ • x^k) (NormedSpace.exp x) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) x
  rw [hx] at h
  have he (N:ℕ):angularPolynomialKernel (angularExponentialTaylor w N)=
      ∑ k∈Finset.range N,(k.factorial:ℂ)⁻¹ • x^k := by
    unfold angularPolynomialKernel angularExponentialTaylor
    simp only [map_sum,map_smul,map_pow,map_mul,Polynomial.aeval_C,Polynomial.aeval_X]
    apply Finset.sum_congr rfl
    intro k _
    rw [←Algebra.smul_def]
  simpa only [he] using h.tendsto_sum_nat

#print axioms angularPolynomialCoordinates_sum
#print axioms angularPolynomialKernel_expansion
#print axioms angularPolynomialKernel_operator
#print axioms angularExponentialTaylor_tendsto
end Wigner.Opposing.Tube
