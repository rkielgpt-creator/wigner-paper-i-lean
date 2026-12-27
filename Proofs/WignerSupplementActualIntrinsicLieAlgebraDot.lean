module
public import WignerSupplementOneParameterActualIntrinsicAdjointCommutatorCoreDot
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! The actual tangent Lie algebra of the given real analytic
local group chart. Alternating is not assumed: the literal
conjugation chart is zero on the first axis and the identity on
the second axis and diagonal, as actual germs. Its symmetric
Hessian therefore has zero mixed diagonal. This mixed Hessian
is exactly the previously constructed differential of Ad.
Together with the genuine ambient adjoint commutator identity,
this supplies the actual local LieRing and LieAlgebra. No
matrix representation, ambient rank, or external Lie structure
is introduced. -/
noncomputable section
namespace Wigner.Supplement51.Parametric
open Wigner.SupplementPV Filter Set
open scoped Topology ContDiff

section Calculus
variable {A B F D : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The derivative of an actual derivative field along a fixed
linear argument, followed by any fixed continuous linear map.
Only actual analyticity at the origin is needed. -/
theorem intrinsicFDerivField_linear_zero_dot (f : B→F)
    (hf : AnalyticAt ℝ f (0:B)) (L : A→L[ℝ] B)
    (P : (B→L[ℝ] F)→L[ℝ] D) :
    fderiv ℝ (fun x=>P (fderiv ℝ f (L x))) (0:A)=
      P.comp ((fderiv ℝ (fderiv ℝ f) (0:B)).comp L) := by
  have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (0:B)) (L 0) := by
    rw [map_zero]
    exact hf.fderiv.differentiableAt.hasFDerivAt
  have hL := hD.comp (0:A) L.hasFDerivAt
  exact (P.hasFDerivAt.comp (0:A) hL).fderiv

/-- The true second derivative of a local analytic map composed
with a linear map is the actual Hessian on the two transported
directions. This proof uses a genuine neighborhood chain rule,
not a global smooth extension or a differentiated pointwise
identity. -/
theorem intrinsicSecondFDeriv_linear_zero_dot (f : B→F)
    (hf : AnalyticAt ℝ f (0:B)) (L : A→L[ℝ] B) (u v : A) :
    fderiv ℝ (fderiv ℝ (fun x=>f (L x))) (0:A) u v=
      fderiv ℝ (fderiv ℝ f) (0:B) (L u) (L v) := by
  let P : (B→L[ℝ] F)→L[ℝ] (A→L[ℝ] F) := ContinuousLinearMap.precomp F L
  have hC : ContinuousAt L (0:A) := L.continuous.continuousAt
  have hT : Tendsto L (𝓝 (0:A)) (𝓝 (0:B)) := by
    simpa only [map_zero] using hC.tendsto
  have he : fderiv ℝ (fun x=>f (L x)) =ᶠ[𝓝 (0:A)]
      (fun x=>P (fderiv ℝ f (L x))) := by
    filter_upwards [hT.eventually hf.eventually_analyticAt] with x hx
    exact (hx.differentiableAt.hasFDerivAt.comp x L.hasFDerivAt).fderiv
  have h := he.fderiv_eq.trans (intrinsicFDerivField_linear_zero_dot f hf L P)
  exact DFunLike.congr_fun (DFunLike.congr_fun h u) v

end Calculus

section Intrinsic
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

/-- All three germs are literal group identities in the actual
open coordinate target. In particular the two identity germs
use the genuine right inverse only for points in that target. -/
theorem intrinsicConjugation_axes_diagonal_germs_dot :
    ((fun x : E=>oneParamActualChartConjugationDot C (x,0)) =ᶠ[𝓝 (0:E)] (fun _=>0)) ∧
    ((fun x : E=>oneParamActualChartConjugationDot C (0,x)) =ᶠ[𝓝 (0:E)] id) ∧
    ((fun x : E=>oneParamActualChartConjugationDot C (x,x)) =ᶠ[𝓝 (0:E)] id) := by
  obtain ⟨hTarget,hIdentity⟩ := paper_chart_identity C
  have hNear : ∀ᶠ x : E in 𝓝 (0:E), x∈C.chart.target :=
    C.chart.open_target.mem_nhds hTarget
  refine ⟨?_,?_,?_⟩
  · exact Filter.Eventually.of_forall (fun x=>by
      change C.chart ((C.chart.symm x*C.chart.symm 0)*(C.chart.symm x)⁻¹)=0
      simp only [hIdentity,mul_one,mul_inv_cancel,C.chart_one])
  · filter_upwards [hNear] with x hx
    change C.chart ((C.chart.symm 0*C.chart.symm x)*(C.chart.symm 0)⁻¹)=x
    simpa only [hIdentity,one_mul,inv_one,mul_one] using C.chart.right_inv hx
  · filter_upwards [hNear] with x hx
    change C.chart ((C.chart.symm x*C.chart.symm x)*(C.chart.symm x)⁻¹)=x
    simpa only [mul_assoc,mul_inv_cancel,mul_one] using C.chart.right_inv hx

/-- The mixed Hessian of literal conjugation is not an abstract
bracket proxy. Its right partial derivative is the previously
defined actual chart Ad. Thus the mixed Hessian equals dAd
on the actual two tangent directions. -/
theorem intrinsicConjugation_mixed_hessian_dot (u v : E) :
    oneParamActualChartBracketDot C u v=
      fderiv ℝ (fderiv ℝ (oneParamActualChartConjugationDot C)) (0:E×E) (u,0) (0,v) := by
  have h := intrinsicFDerivField_linear_zero_dot
    (oneParamActualChartConjugationDot C) (oneParamActualChartConjugation_analytic_dot C)
    (ContinuousLinearMap.inl ℝ E E) (oneParamChartRightPartialMapDot E)
  exact DFunLike.congr_fun (DFunLike.congr_fun h u) v

/-- Actual conjugation has vanishing mixed diagonal: the true
Hessian is symmetric, its pure-axis terms vanish, and its
diagonal term also vanishes. Hence twice its mixed diagonal
is zero in the real tangent space. -/
theorem intrinsicChartBracket_self_dot (u : E) :
    oneParamActualChartBracketDot C u u=0 := by
  let f := oneParamActualChartConjugationDot C
  let H := fderiv ℝ (fderiv ℝ f) (0:E×E)
  let L : E→L[ℝ] E×E := ContinuousLinearMap.inl ℝ E E
  let R : E→L[ℝ] E×E := ContinuousLinearMap.inr ℝ E E
  have hf : AnalyticAt ℝ f (0:E×E) := oneParamActualChartConjugation_analytic_dot C
  have hSym : IsSymmSndFDerivAt ℝ f (0:E×E) :=
    (show ContDiffAt ℝ ω f (0:E×E) from hf.contDiffAt).isSymmSndFDerivAt_of_omega
  obtain ⟨hL,hR,hDiag⟩ := intrinsicConjugation_axes_diagonal_germs_dot C
  have hL' : (fun x=>f (L x)) =ᶠ[𝓝 (0:E)] (fun _=>0) := hL
  have hR' : (fun x=>f (R x)) =ᶠ[𝓝 (0:E)] id := hR
  have hDiag' : (fun x=>f ((L+R) x)) =ᶠ[𝓝 (0:E)] id := by
    filter_upwards [hDiag] with x hx
    change f ((x,0)+(0,x))=id x
    have hPair : ((x,(0:E))+((0:E),x))=(x,x) := Prod.ext (add_zero _) (zero_add _)
    rw [hPair]
    exact hx
  have hLder : fderiv ℝ (fun x=>f (L x)) =ᶠ[𝓝 (0:E)]
      fderiv ℝ (fun _ : E=>(0:E)) := hL'.fderiv
  have hRder : fderiv ℝ (fun x=>f (R x)) =ᶠ[𝓝 (0:E)]
      fderiv ℝ (id:E→E) := hR'.fderiv
  have hDiagDer : fderiv ℝ (fun x=>f ((L+R) x)) =ᶠ[𝓝 (0:E)]
      fderiv ℝ (id:E→E) := hDiag'.fderiv
  have hLL : H (L u) (L u)=0 := by
    change fderiv ℝ (fderiv ℝ f) (0:E×E) (L u) (L u)=0
    rw [←intrinsicSecondFDeriv_linear_zero_dot f hf L u u,hLder.fderiv_eq]
    simp
  have hRR : H (R u) (R u)=0 := by
    change fderiv ℝ (fderiv ℝ f) (0:E×E) (R u) (R u)=0
    rw [←intrinsicSecondFDeriv_linear_zero_dot f hf R u u,hRder.fderiv_eq]
    have hid : fderiv ℝ (id : E → E) = fun _ => ContinuousLinearMap.id ℝ E :=
      funext fun x => fderiv_id
    rw [hid,fderiv_const_apply]
    rfl
  have hDD : H ((L+R) u) ((L+R) u)=0 := by
    change fderiv ℝ (fderiv ℝ f) (0:E×E) ((L+R) u) ((L+R) u)=0
    rw [←intrinsicSecondFDeriv_linear_zero_dot f hf (L+R) u u,hDiagDer.fderiv_eq]
    have hid : fderiv ℝ (id : E → E) = fun _ => ContinuousLinearMap.id ℝ E :=
      funext fun x => fderiv_id
    rw [hid,fderiv_const_apply]
    rfl
  have hCross : H (L u) (R u)+H (R u) (L u)=0 := by
    rw [add_comm]
    simpa only [FunLike.coe_add,Pi.add_apply,map_add,hLL,hRR,zero_add,add_zero] using hDD
  have hSwap : H (R u) (L u)=H (L u) (R u) := hSym (R u) (L u)
  rw [hSwap] at hCross
  have hDouble : (2:ℝ) • H (L u) (R u)=0 := by
    simpa only [two_smul] using hCross
  rw [intrinsicConjugation_mixed_hessian_dot C]
  have hZero := congrArg (fun x : E=>(1/2:ℝ) • x) hDouble
  simpa only [smul_smul,smul_zero,show (1/2:ℝ)*2=1 by norm_num,one_smul] using! hZero

/-- Skew follows from actual alternating and the already
proved genuine continuous bilinear bracket. -/
theorem intrinsicChartBracket_skew_dot (u v : E) :
    oneParamActualChartBracketDot C u v= -oneParamActualChartBracketDot C v u := by
  let B := oneParamActualChartBracketDot C
  have h : B u v+B v u=0 := by
    rw [add_comm]
    simpa only [B,map_add,FunLike.coe_add,Pi.add_apply,intrinsicChartBracket_self_dot C,
      zero_add,add_zero] using intrinsicChartBracket_self_dot C (u+v)
  have hh : B u v=0-B v u := eq_sub_iff_add_eq.mpr h
  simpa only [zero_sub] using hh

/-- Genuine ambient Leibniz / Jacobi from the actual adjoint
commutator theorem, evaluated on the remaining tangent vector.
This is not merely a held-frame identity. -/
theorem intrinsicChartBracket_leibniz_dot (u v w : E) :
    oneParamActualChartBracketDot C u (oneParamActualChartBracketDot C v w)=
      oneParamActualChartBracketDot C (oneParamActualChartBracketDot C u v) w+
      oneParamActualChartBracketDot C v (oneParamActualChartBracketDot C u w) := by
  have h := DFunLike.congr_fun (oneParamActualChartBracket_commutator_dot C u v) w
  simp only [ContinuousLinearMap.comp_apply,FunLike.coe_sub,Pi.sub_apply] at h
  exact (eq_sub_iff_add_eq.mp h).symm

/-- A specific actual LieRing, used only via an explicit local
instance in later proofs. Its additive group is the existing
real tangent additive group; the bracket is the genuine dAd. -/
@[instance_reducible] def intrinsicChartLieRingDot : LieRing E where
  toAddCommGroup := inferInstance
  bracket := fun u v=>oneParamActualChartBracketDot C u v
  add_lie := fun u v w=>by simp only [map_add,FunLike.coe_add,Pi.add_apply]
  lie_add := fun u v w=>map_add (oneParamActualChartBracketDot C u) v w
  lie_self := intrinsicChartBracket_self_dot C
  leibniz_lie := intrinsicChartBracket_leibniz_dot C

/-- The existing real module, with the exact actual bracket as
its Lie operation. There is no global instance overriding any
other bracket on the coordinate type. -/
@[instance_reducible] def intrinsicChartLieAlgebraDot : @LieAlgebra ℝ E _ (intrinsicChartLieRingDot C) := by
  let mod : Module ℝ E := inferInstance
  letI : LieRing E := intrinsicChartLieRingDot C
  refine { toModule := mod, lie_smul := ?_ }
  intro t u v
  change oneParamActualChartBracketDot C u (t • v)=t • oneParamActualChartBracketDot C u v
  exact map_smul (oneParamActualChartBracketDot C u) t v

theorem intrinsicChartLieRing_bracket_dot (u v : E) :
    letI : LieRing E := intrinsicChartLieRingDot C
    ⁅u,v⁆=oneParamActualChartBracketDot C u v := rfl

end Intrinsic

#print axioms intrinsicFDerivField_linear_zero_dot
#print axioms intrinsicSecondFDeriv_linear_zero_dot
#print axioms intrinsicConjugation_axes_diagonal_germs_dot
#print axioms intrinsicConjugation_mixed_hessian_dot
#print axioms intrinsicChartBracket_self_dot
#print axioms intrinsicChartBracket_skew_dot
#print axioms intrinsicChartBracket_leibniz_dot
#print axioms intrinsicChartLieRingDot
#print axioms intrinsicChartLieAlgebraDot
#print axioms intrinsicChartLieRing_bracket_dot

end Wigner.Supplement51.Parametric
