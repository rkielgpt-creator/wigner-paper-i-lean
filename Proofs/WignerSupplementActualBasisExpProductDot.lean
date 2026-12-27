module
public import WignerSupplementActualComplementFactorRigidityDot
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

@[expose] public section

/-! Actual ordered products of matrix exponentials of elements
of a Lie subalgebra. Conjugation by these exponentials preserves
the actual Lie subspace, by a genuine analytic linear ODE and
the real-analytic identity theorem. The true left logarithmic
derivative of every such finite scalar-coordinate product lies
in the Lie subspace. No ambient Lie rank assumption. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Filter Set
open scoped Topology ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Invariance of a closed submodule under an actual analytic
solution of a constant linear ODE. -/
theorem analyticLinearODE_eventually_mem_dot (f : ℝ → E) (L : E →L[ℝ] E)
    (P : Submodule ℝ E) (hclosed : IsClosed (P : Set E))
    (hf : AnalyticAt ℝ f 0) (hf₀ : f 0 ∈ P)
    (hL : ∀ x ∈ P, L x ∈ P)
    (hODE : deriv f =ᶠ[𝓝 0] (fun t => L (f t))) :
    ∀ᶠ t : ℝ in 𝓝 0, f t ∈ P := by
  apply ordinaryTaylorCoeff_eventually_mem_closedSubmodule_dot _ P hclosed hf
  intro n
  induction n with
  | zero => simpa only [ordinaryTaylorCoeff_zero_dot] using hf₀
  | succ n ih =>
    have h := ordinaryTaylorCoeff_congr_dot hODE n
    rw [ordinaryTaylorCoeff_deriv_dot,ordinaryTaylorCoeff_clm_comp_dot L _ n hf.contDiffAt] at h
    have he : ordinaryTaylorCoeffDot f (n+1) =
        (((n+1:ℕ):ℝ)⁻¹) • L (ordinaryTaylorCoeffDot f n) := by
      rw [←h,smul_smul,inv_mul_cancel₀ (by positivity : ((n+1:ℕ):ℝ) ≠ 0),one_smul]
    rw [he]
    exact P.smul_mem _ (hL _ ih)

#print axioms analyticLinearODE_eventually_mem_dot
end Wigner.SupplementPV.AnalyticWordControlDot

namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot Matrix Filter Set NormedSpace
open scoped Matrix.Norms.Operator Topology ContDiff
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

def paperExpConjCurveDot {d : ℕ} (z v : Mat d) (t : ℝ) : Mat d :=
  exp (t • (-z))*v*exp (t • z)

theorem paperExpConjCurve_analytic_dot {d : ℕ} (z v : Mat d) (t : ℝ) :
    AnalyticAt ℝ (paperExpConjCurveDot z v) t := by
  have hL : AnalyticAt ℝ (fun s : ℝ => exp (s•(-z))) t :=
    (NormedSpace.exp_analytic (𝕂:=ℝ) _).comp (analyticAt_id.smul analyticAt_const)
  have hR : AnalyticAt ℝ (fun s : ℝ => exp (s•z)) t :=
    (NormedSpace.exp_analytic (𝕂:=ℝ) _).comp (analyticAt_id.smul analyticAt_const)
  exact (hL.mul analyticAt_const).mul hR

theorem paperExpConjCurve_hasDerivAt_dot {d : ℕ} (z v : Mat d) (t : ℝ) :
    HasDerivAt (paperExpConjCurveDot z v) (-(paperMatrixAdDot d z (paperExpConjCurveDot z v t))) t := by
  have hL := hasDerivAt_exp_smul_const' (𝕂:=ℝ) (-z) t
  have hR := hasDerivAt_exp_smul_const (𝕂:=ℝ) z t
  convert (hL.mul_const v).mul hR using 1 <;> try rfl
  rw [paperMatrixAd_apply_dot,paperExpConjCurveDot]
  noncomm_ring

theorem paperExpConjCurve_mem_lieSubalgebra_dot {d : ℕ} (G : LieSubalgebra ℝ (Mat d))
    (z v : Mat d) (hz : z ∈ G) (hv : v ∈ G) (t : ℝ) :
    paperExpConjCurveDot z v t ∈ G := by
  let S := G.toSubmodule
  let L : Mat d →L[ℝ] Mat d := -(paperMatrixAdDot d z)
  have hclosed : IsClosed (S : Set (Mat d)) := S.isClosed_of_finiteDimensional
  have hL (x : Mat d) (hx : x ∈ S) : L x ∈ S := by
    change -(paperMatrixAdDot d z x) ∈ S
    apply S.neg_mem
    rw [paperMatrixAd_apply_dot,←LieRing.of_associative_ring_bracket]
    exact G.lie_mem hz hx
  have h₀ : paperExpConjCurveDot z v 0 ∈ S := by
    simpa only [paperExpConjCurveDot,zero_smul,exp_zero,Matrix.one_mul,Matrix.mul_one] using (show v ∈ S from hv)
  have hODE : deriv (paperExpConjCurveDot z v) =ᶠ[𝓝 0]
      (fun s => L (paperExpConjCurveDot z v s)) :=
    Eventually.of_forall fun s => (paperExpConjCurve_hasDerivAt_dot z v s).deriv
  have hNear := analyticLinearODE_eventually_mem_dot (paperExpConjCurveDot z v) L S hclosed
    (paperExpConjCurve_analytic_dot z v 0) h₀ hL hODE
  obtain ⟨Q,hQ⟩ := S.exists_isCompl
  let P : Mat d →L[ℝ] Mat d := (Q.projection S hQ.symm).toContinuousLinearMap
  have hP (x : Mat d) : P x=0 ↔ x∈S := Submodule.projection_apply_eq_zero_iff hQ.symm
  have hPA : AnalyticOnNhd ℝ (fun s => P (paperExpConjCurveDot z v s)) Set.univ :=
    fun s _ => (P.analyticAt _).comp (paperExpConjCurve_analytic_dot z v s)
  have hPeq : (fun s => P (paperExpConjCurveDot z v s)) =ᶠ[𝓝 0] (fun _ => 0) :=
    hNear.mono fun s hs => (hP _).mpr hs
  have he := hPA.eq_of_eventuallyEq (fun s _ => analyticAt_const) hPeq
  exact (hP _).mp (congrFun he t)

theorem paperExp_inverse_conj_mem_lieSubalgebra_dot {d : ℕ} (G : LieSubalgebra ℝ (Mat d))
    (z v : Mat d) (hz : z ∈ G) (hv : v ∈ G) (t : ℝ) :
    (exp (t•z))⁻¹*v*exp (t•z) ∈ G := by
  rw [show (exp (t•z))⁻¹ = exp (t•(-z)) from by
    rw [Matrix.nonsing_inv_eq_ringInverse,smul_neg]
    exact Ring.inverse_exp (t • z)]
  exact paperExpConjCurve_mem_lieSubalgebra_dot G z v hz hv t

/-- Ordered actual product of scalar multiples of fixed
exponential generators. The list order is retained. -/
def paperBasisExpProductDot {d : ℕ} {I : Type*} (s : List I)
    (z : I → Mat d) (a : I → ℝ) : Mat d :=
  (s.map (fun i => exp (a i • z i))).prod

theorem paperBasisExpProduct_zero_dot {d : ℕ} {I : Type*} (s : List I) (z : I → Mat d) :
    paperBasisExpProductDot s z (fun _ => 0) = 1 := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [paperBasisExpProductDot,List.map_cons,List.prod_cons,zero_smul,exp_zero,Matrix.one_mul]
    simpa only [paperBasisExpProductDot,zero_smul,exp_zero] using ih

theorem paperBasisExpProduct_isUnit_dot {d : ℕ} {I : Type*} (s : List I) (z : I → Mat d) (a : I → ℝ) :
    IsUnit (paperBasisExpProductDot s z a) := by
  induction s with
  | nil => exact isUnit_one
  | cons i s ih =>
    exact (NormedSpace.isUnit_exp (a i • z i)).mul ih

theorem paperBasisExpProduct_conj_mem_dot {d : ℕ} {I : Type*}
    (G : LieSubalgebra ℝ (Mat d)) (s : List I) (z : I → Mat d) (a : I → ℝ)
    (hz : ∀ i ∈ s,z i ∈ G) (v : Mat d) (hv : v ∈ G) :
    (paperBasisExpProductDot s z a)⁻¹*v*paperBasisExpProductDot s z a ∈ G := by
  induction s generalizing v with
  | nil => simpa [paperBasisExpProductDot] using hv
  | cons i s ih =>
    let H := exp (a i • z i)
    let T := paperBasisExpProductDot s z a
    have hH : H⁻¹*v*H ∈ G :=
      paperExp_inverse_conj_mem_lieSubalgebra_dot G (z i) v (hz i (by simp)) hv (a i)
    have hT := ih (fun j hj => hz j (List.mem_cons_of_mem _ hj)) (H⁻¹*v*H) hH
    change (H*T)⁻¹*v*(H*T) ∈ G
    rw [Matrix.mul_inv_rev]
    have he : (T⁻¹*H⁻¹)*v*(H*T) = T⁻¹*(H⁻¹*v*H)*T := by noncomm_ring
    rw [he]
    exact hT

/-- Analyticity of the literal finite ordered matrix product in
any real Banach parameter space. -/
theorem paperBasisExpProduct_analytic_dot {d : ℕ} {I E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : List I) (z : I → Mat d)
    (a : I → E → ℝ) (t : E) (ha : ∀ i ∈ s, AnalyticAt ℝ (a i) t) :
    AnalyticAt ℝ (fun u => paperBasisExpProductDot s z (fun i => a i u)) t := by
  induction s with
  | nil => exact analyticAt_const
  | cons i s ih =>
    have hi : AnalyticAt ℝ (fun u => exp (a i u • z i)) t :=
      (NormedSpace.exp_analytic (𝕂:=ℝ) _).comp ((ha i (by simp)).smul analyticAt_const)
    have ht := ih (fun j hj => ha j (List.mem_cons_of_mem _ hj))
    exact hi.mul ht

/-- Actual two-curve left derivative product rule. -/
theorem paperMatrixLeftBody_mul_dot {d : ℕ} (U V : ℝ → Mat d) (t : ℝ)
    (hU : DifferentiableAt ℝ U t) (hV : DifferentiableAt ℝ V t) (hu : IsUnit (U t)) :
    paperMatrixLeftBodyDot (fun x => U x*V x) t =
      (V t)⁻¹*paperMatrixLeftBodyDot U t*V t+paperMatrixLeftBodyDot V t := by
  have hprod := (hU.hasDerivAt.mul hV.hasDerivAt).deriv
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hui : (U t)⁻¹*U t=1 := Matrix.nonsing_inv_mul _ hdet
  unfold paperMatrixLeftBodyDot
  change (U t * V t)⁻¹ * deriv (U * V) t = _
  erw [hprod,Matrix.mul_inv_rev]
  calc
    _ = (V t)⁻¹*((U t)⁻¹*deriv U t)*V t+
        (V t)⁻¹*((U t)⁻¹*U t)*deriv V t := by noncomm_ring
    _ = _ := by rw [hui,Matrix.mul_one]

theorem paperExpScalar_leftBody_dot {d : ℕ} (z : Mat d) (a : ℝ → ℝ) (t : ℝ)
    (ha : DifferentiableAt ℝ a t) :
    paperMatrixLeftBodyDot (fun x => exp (a x • z)) t = deriv a t • z := by
  have h := (hasDerivAt_exp_smul_const (𝕂:=ℝ) z (a t)).scomp t ha.hasDerivAt
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (NormedSpace.isUnit_exp (a t • z))
  unfold paperMatrixLeftBodyDot
  erw [h.deriv,mul_smul_comm,←mul_assoc,Matrix.nonsing_inv_mul _ hdet,Matrix.one_mul]

/-- The product of actual scalar coordinate exponentials has
its true ordinary left logarithmic derivative in the generated
Lie subalgebra. -/
theorem paperBasisExpProduct_leftBody_mem_dot {d : ℕ} {I : Type*}
    (G : LieSubalgebra ℝ (Mat d)) (s : List I) (z : I → Mat d)
    (a : I → ℝ → ℝ) (t : ℝ) (hz : ∀ i ∈ s,z i ∈ G)
    (ha : ∀ i ∈ s, AnalyticAt ℝ (a i) t) :
    paperMatrixLeftBodyDot (fun u => paperBasisExpProductDot s z (fun i => a i u)) t ∈ G := by
  induction s with
  | nil =>
    have h : paperMatrixLeftBodyDot (fun _ : ℝ => (1:Mat d)) t = 0 := by
      have hconst : deriv (fun _ : ℝ => (1:Mat d)) t = 0 := (hasDerivAt_const t _).deriv
      rw [paperMatrixLeftBodyDot,hconst,mul_zero]
    simpa only [paperBasisExpProductDot,List.map_nil,List.prod_nil,h] using G.zero_mem
  | cons i s ih =>
    let H := fun u : ℝ => exp (a i u • z i)
    let T := fun u : ℝ => paperBasisExpProductDot s z (fun j => a j u)
    have ha' (j) (hj : j ∈ s) := ha j (List.mem_cons_of_mem _ hj)
    have hz' (j) (hj : j ∈ s) := hz j (List.mem_cons_of_mem _ hj)
    have hHd : DifferentiableAt ℝ H t :=
      ((NormedSpace.exp_analytic (𝕂:=ℝ) _).comp
        ((ha i (by simp)).smul analyticAt_const)).differentiableAt
    have hTd : DifferentiableAt ℝ T t := (paperBasisExpProduct_analytic_dot s z a t ha').differentiableAt
    have hHu : IsUnit (H t) := NormedSpace.isUnit_exp _
    have hH : paperMatrixLeftBodyDot H t ∈ G := by
      rw [show paperMatrixLeftBodyDot H t = deriv (a i) t • z i from
        paperExpScalar_leftBody_dot (z i) (a i) t (ha i (by simp)).differentiableAt]
      exact G.smul_mem _ (hz i (by simp))
    have hT : paperMatrixLeftBodyDot T t ∈ G := ih hz' ha'
    change paperMatrixLeftBodyDot (fun u => H u*T u) t ∈ G
    rw [paperMatrixLeftBody_mul_dot H T t hHd hTd hHu]
    exact G.add_mem (paperBasisExpProduct_conj_mem_dot G s z (fun j => a j t) hz' _ hH) hT

#print axioms paperExpConjCurve_analytic_dot
#print axioms paperExpConjCurve_hasDerivAt_dot
#print axioms paperExpConjCurve_mem_lieSubalgebra_dot
#print axioms paperExp_inverse_conj_mem_lieSubalgebra_dot
#print axioms paperBasisExpProduct_zero_dot
#print axioms paperBasisExpProduct_isUnit_dot
#print axioms paperBasisExpProduct_conj_mem_dot
#print axioms paperBasisExpProduct_analytic_dot
#print axioms paperMatrixLeftBody_mul_dot
#print axioms paperExpScalar_leftBody_dot
#print axioms paperBasisExpProduct_leftBody_mem_dot
end Flandrin.Graph
