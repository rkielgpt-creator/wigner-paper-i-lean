module
public import WignerSupplementOneParameterActualGroupAdjointLawDot
public import SupplementHalfCurveDerivative
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Group

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Wigner.SupplementPV
open scoped Topology

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

/-- Actual derivative of the literal local group multiplication.
The two coordinate-axis restrictions are the identity on true
chart target neighborhoods, as in the author's native square
derivative. The whole derivative is addition, not a presumed
global Euclidean group law. -/
theorem oneParamActualChartProduct_hasFDerivAt_dot :
    HasFDerivAt (paperChartProduct C)
      ((ContinuousLinearMap.fst ℝ E E)+(ContinuousLinearMap.snd ℝ E E)) (0:E×E) := by
  let D := fderiv ℝ (paperChartProduct C) (0:E×E)
  have hd : HasFDerivAt (paperChartProduct C) D (0:E×E) :=
    C.mul_analytic.hasStrictFDerivAt.hasFDerivAt
  obtain ⟨ht,hzero⟩ := paper_chart_identity C
  have hi := hasFDerivAt_id (𝕜:=ℝ) (0:E)
  have hc := hasFDerivAt_const (𝕜:=ℝ) (0:E) (0:E)
  let I := ContinuousLinearMap.id ℝ E
  have hleft : D.comp (I.prod 0)=I := by
    have h := hd.comp (f:=fun x=>(x,0)) (0:E) (hi.prodMk hc)
    refine (h.congr_of_eventuallyEq ?_).unique hi
    filter_upwards [C.chart.open_target.mem_nhds ht] with x hx
    simp [paperChartProduct,Function.comp,hzero,C.chart.right_inv hx]
  have hright : D.comp ((0:E→L[ℝ]E).prod I)=I := by
    have h := hd.comp (f:=fun x=>(0,x)) (0:E) (hc.prodMk hi)
    refine (h.congr_of_eventuallyEq ?_).unique hi
    filter_upwards [C.chart.open_target.mem_nhds ht] with x hx
    simp [paperChartProduct,Function.comp,hzero,C.chart.right_inv hx]
  have hD : D=(ContinuousLinearMap.fst ℝ E E)+(ContinuousLinearMap.snd ℝ E E) := by
    apply ContinuousLinearMap.ext
    intro z
    have hl : D (z.1,0)=z.1 := DFunLike.congr_fun hleft z.1
    have hr : D (0,z.2)=z.2 := DFunLike.congr_fun hright z.2
    change D z=z.1+z.2
    calc
      D z=D ((z.1,0)+(0,z.2)) := by congr 1; simp
      _=D (z.1,0)+D (0,z.2) := map_add D _ _
      _=_ := by rw [hl,hr]
  rw [hD] at hd
  exact hd

/-- Literal product of two actual increments through identity.
Continuity ensures that the totalized chart inverse is used only
on the genuine source at all nearby times. -/
theorem oneParamActualProductIncrement_hasDerivAt_dot (a b : ℝ→G) (u v : E)
    (ha₀ : a 0=1) (hb₀ : b 0=1) (ha : ContinuousAt a 0) (hb : ContinuousAt b 0)
    (hA : HasDerivAt (fun s=>C.chart (a s)) u 0)
    (hB : HasDerivAt (fun s=>C.chart (b s)) v 0) :
    HasDerivAt (fun s : ℝ=>C.chart (a s*b s)) (u+v) 0 := by
  have hTa : Tendsto a (𝓝 0) (𝓝 (1:G)) := by simpa only [ha₀] using ha.tendsto
  have hTb : Tendsto b (𝓝 0) (𝓝 (1:G)) := by simpa only [hb₀] using hb.tendsto
  have hSa := hTa.eventually (C.chart.open_source.mem_nhds C.one_mem)
  have hSb := hTb.eventually (C.chart.open_source.mem_nhds C.one_mem)
  let H := fun s : ℝ=>(C.chart (a s),C.chart (b s))
  have hH₀ : H 0=0 := by simp [H,ha₀,hb₀,C.chart_one]
  have hH : HasDerivAt H (u,v) 0 := hA.prodMk hB
  have hd := (oneParamActualChartProduct_hasFDerivAt_dot C).comp_hasDerivAt_of_eq 0 hH hH₀.symm
  have hEq : (fun s : ℝ=>C.chart (a s*b s)) =ᶠ[𝓝 0] paperChartProduct C ∘ H := by
    filter_upwards [hSa,hSb] with s hsa hsb
    change C.chart (a s*b s)=C.chart (C.chart.symm (C.chart (a s))*C.chart.symm (C.chart (b s)))
    rw [C.chart.left_inv hsa,C.chart.left_inv hsb]
  exact hd.congr_of_eventuallyEq hEq

/-- True conjugation of an actual increment. The constant conjugating
element only needs its actual differentiability at the identity
argument, not joint differentiability outside the local chart. -/
theorem oneParamActualConjugatedIncrement_hasDerivAt_dot
    (a : G) (h : ℝ→G) (w : E)
    (ha : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C a) 0)
    (h₀ : h 0=1) (hc : ContinuousAt h 0)
    (hw : HasDerivAt (fun s=>C.chart (h s)) w 0) :
    HasDerivAt (fun s : ℝ=>C.chart ((a*h s)*a⁻¹)) (oneParamActualGroupAdDot C a w) 0 := by
  let H := fun s : ℝ=>C.chart (h s)
  have hH₀ : H 0=0 := by simp [H,h₀,C.chart_one]
  have hT : Tendsto h (𝓝 0) (𝓝 (1:G)) := by simpa only [h₀] using hc.tendsto
  have hS := hT.eventually (C.chart.open_source.mem_nhds C.one_mem)
  have hd := ha.hasFDerivAt.comp_hasDerivAt_of_eq 0 hw hH₀.symm
  have he : (fun s : ℝ=>C.chart ((a*h s)*a⁻¹)) =ᶠ[𝓝 0]
      oneParamActualGroupConjugationDot C a ∘ H := by
    filter_upwards [hS] with s hs
    change C.chart ((a*h s)*a⁻¹)=C.chart ((a*C.chart.symm (C.chart (h s)))*a⁻¹)
    rw [C.chart.left_inv hs]
  exact hd.congr_of_eventuallyEq he

/-- The derivative of true inverse increments through identity is
minus the original body. We first differentiate the actual analytic
local inverse, then use the identity h*h⁻¹=1 and the genuine
product derivative to determine its derivative. -/
theorem oneParamActualInverseIncrement_hasDerivAt_dot
    (h : ℝ→G) (w : E) (h₀ : h 0=1) (hc : ContinuousAt h 0)
    (hw : HasDerivAt (fun s=>C.chart (h s)) w 0) :
    HasDerivAt (fun s : ℝ=>C.chart ((h s)⁻¹)) (-w) 0 := by
  let H := fun s : ℝ=>C.chart (h s)
  let I := fun y : E=>C.chart ((C.chart.symm y)⁻¹)
  let v := fderiv ℝ I 0 w
  have hH₀ : H 0=0 := by simp [H,h₀,C.chart_one]
  have hT : Tendsto h (𝓝 0) (𝓝 (1:G)) := by simpa only [h₀] using hc.tendsto
  have hS := hT.eventually (C.chart.open_source.mem_nhds C.one_mem)
  have hFD : HasFDerivAt I (fderiv ℝ I 0) 0 := C.inv_analytic.differentiableAt.hasFDerivAt
  have hd := hFD.comp_hasDerivAt_of_eq 0 hw hH₀.symm
  have he : (fun s : ℝ=>C.chart ((h s)⁻¹)) =ᶠ[𝓝 0] I∘H := by
    filter_upwards [hS] with s hs
    change C.chart ((h s)⁻¹)=C.chart ((C.chart.symm (C.chart (h s)))⁻¹)
    rw [C.chart.left_inv hs]
  have hi : HasDerivAt (fun s : ℝ=>C.chart ((h s)⁻¹)) v 0 := hd.congr_of_eventuallyEq he
  have hi₀ : (h 0)⁻¹=1 := by simp [h₀]
  have hp := oneParamActualProductIncrement_hasDerivAt_dot C h (fun s=>(h s)⁻¹) w v
    h₀ hi₀ hc hc.inv hw hi
  have hz : HasDerivAt (fun s : ℝ=>C.chart (h s*(h s)⁻¹)) 0 0 := by
    simpa only [mul_inv_cancel,C.chart_one] using hasDerivAt_const (0:ℝ) (0:E)
  have hSum : w+v=0 := hp.unique hz
  have hv : v=-w := by
    calc
      v=-w+(w+v) := by simp [←add_assoc]
      _=-w := by rw [hSum,add_zero]
  rw [hv] at hi
  exact hi

/-- Exact left increment of a product of two arbitrary actual group
curves at a genuine base time. The suffix contribution is the
adjoint of the inverse of that suffix value. -/
theorem oneParamActualProduct_leftIncrement_hasDerivAt_dot
    (a b : ℝ→G) (t : ℝ) (u v : E)
    (ha : ContinuousAt a t) (hb : ContinuousAt b t)
    (hConj : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C ((b t)⁻¹)) 0)
    (hA : HasDerivAt (fun s : ℝ=>C.chart ((a t)⁻¹*a (t+s))) u 0)
    (hB : HasDerivAt (fun s : ℝ=>C.chart ((b t)⁻¹*b (t+s))) v 0) :
    HasDerivAt (fun s : ℝ=>C.chart ((a t*b t)⁻¹*(a (t+s)*b (t+s))))
      (oneParamActualGroupAdDot C ((b t)⁻¹) u+v) 0 := by
  let A := fun s : ℝ=>(a t)⁻¹*a (t+s)
  let B := fun s : ℝ=>(b t)⁻¹*b (t+s)
  let H := fun s : ℝ=>((b t)⁻¹*A s)*b t
  have hA₀ : A 0=1 := by simp [A]
  have hB₀ : B 0=1 := by simp [B]
  have hH₀ : H 0=1 := by simp [H,hA₀]
  have hs : ContinuousAt (fun s : ℝ=>t+s) 0 := continuousAt_const.add continuousAt_id
  have hAc : ContinuousAt A 0 :=
    continuousAt_const.mul ((show ContinuousAt a (t+0) by simpa only [add_zero] using ha).comp hs)
  have hBc : ContinuousAt B 0 :=
    continuousAt_const.mul ((show ContinuousAt b (t+0) by simpa only [add_zero] using hb).comp hs)
  have hHc : ContinuousAt H 0 := (continuousAt_const.mul hAc).mul continuousAt_const
  have hd : HasDerivAt (fun s=>C.chart (H s)) (oneParamActualGroupAdDot C ((b t)⁻¹) u) 0 := by
    simpa only [H,inv_inv] using
      oneParamActualConjugatedIncrement_hasDerivAt_dot C ((b t)⁻¹) A u hConj hA₀ hAc hA
  have he := oneParamActualProductIncrement_hasDerivAt_dot C H B _ v hH₀ hB₀ hHc hBc hd hB
  have hEq : (fun s : ℝ=>C.chart (H s*B s)) =
      fun s=>C.chart ((a t*b t)⁻¹*(a (t+s)*b (t+s))) := by
    funext s
    congr 1
    dsimp only [H,A,B]
    group
  rw [hEq] at he
  exact he

/-- Left increment of the literal inverse curve. The body is the
negative original body conjugated by the original current value. -/
theorem oneParamActualInverse_leftIncrement_hasDerivAt_dot
    (a : ℝ→G) (t : ℝ) (u : E) (ha : ContinuousAt a t)
    (hConj : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (a t)) 0)
    (hA : HasDerivAt (fun s : ℝ=>C.chart ((a t)⁻¹*a (t+s))) u 0) :
    HasDerivAt (fun s : ℝ=>C.chart (((a t)⁻¹)⁻¹*(a (t+s))⁻¹))
      (-(oneParamActualGroupAdDot C (a t) u)) 0 := by
  let A := fun s : ℝ=>(a t)⁻¹*a (t+s)
  have hA₀ : A 0=1 := by simp [A]
  have hs : ContinuousAt (fun s : ℝ=>t+s) 0 := continuousAt_const.add continuousAt_id
  have hAc : ContinuousAt A 0 :=
    continuousAt_const.mul ((show ContinuousAt a (t+0) by simpa only [add_zero] using ha).comp hs)
  have hd := oneParamActualInverseIncrement_hasDerivAt_dot C A u hA₀ hAc hA
  have hAi : (A 0)⁻¹=1 := by simp [hA₀]
  have he := oneParamActualConjugatedIncrement_hasDerivAt_dot C (a t) (fun s=>(A s)⁻¹)
    (-u) hConj hAi hAc.inv hd
  have hEq : (fun s : ℝ=>C.chart ((a t*(A s)⁻¹)*(a t)⁻¹)) =
      fun s=>C.chart (((a t)⁻¹)⁻¹*(a (t+s))⁻¹) := by
    funext s
    congr 1
    dsimp only [A]
    group
  rw [hEq,map_neg] at he
  exact he

/-- The right increment of an actual group curve is the current
group conjugation of its true left increment. -/
theorem oneParamActualRightIncrement_hasDerivAt_dot
    (a : ℝ→G) (t : ℝ) (u : E) (ha : ContinuousAt a t)
    (hConj : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (a t)) 0)
    (hA : HasDerivAt (fun s : ℝ=>C.chart ((a t)⁻¹*a (t+s))) u 0) :
    HasDerivAt (fun s : ℝ=>C.chart (a (t+s)*(a t)⁻¹))
      (oneParamActualGroupAdDot C (a t) u) 0 := by
  let A := fun s : ℝ=>(a t)⁻¹*a (t+s)
  have hA₀ : A 0=1 := by simp [A]
  have hs : ContinuousAt (fun s : ℝ=>t+s) 0 := continuousAt_const.add continuousAt_id
  have hAc : ContinuousAt A 0 :=
    continuousAt_const.mul ((show ContinuousAt a (t+0) by simpa only [add_zero] using ha).comp hs)
  have he := oneParamActualConjugatedIncrement_hasDerivAt_dot C (a t) A u hConj hA₀ hAc hA
  have hEq : (fun s : ℝ=>C.chart ((a t*A s)*(a t)⁻¹))=
      fun s=>C.chart (a (t+s)*(a t)⁻¹) := by
    funext s
    congr 1
    dsimp only [A]
    group
  rw [hEq] at he
  exact he

/-- Exact ordinary left increment derivative of the actual scaled
line itself. True analytic increment at the physical body point
supplies the derivative; scaling time contributes precisely δ. -/
theorem oneParamActualScaledLine_leftIncrement_hasDerivAt_dot
    (g : ℝ→ℝ→G) (p δ t : ℝ)
    (hInc : AnalyticAt ℝ (oneParamLineIncrementDot C g) ((p,δ*t),0)) :
    HasDerivAt (fun s : ℝ=>C.chart ((g p (δ*t))⁻¹*g p (δ*(t+s))))
      (δ • oneParamLineBodyDot C g (δ*t) p) 0 := by
  let H := fun s : ℝ=>oneParamLineIncrementDot C g ((p,δ*t),s)
  have hL : AnalyticAt ℝ (fun s : ℝ=>((p,δ*t),s)) 0 := analyticAt_const.prod analyticAt_id
  have hA : AnalyticAt ℝ H 0 := hInc.comp hL
  have hd : HasDerivAt H (oneParamLineBodyDot C g (δ*t) p) 0 :=
    hA.differentiableAt.hasDerivAt
  have hScale : HasDerivAt (fun s : ℝ=>δ*s) δ 0 := by
    simpa only [id,mul_one] using (hasDerivAt_id (0:ℝ)).const_mul δ
  have he := hd.scomp_of_eq 0 hScale (by simp)
  have hEq : H ∘ (fun s : ℝ=>δ*s) =
      fun s=>C.chart ((g p (δ*t))⁻¹*g p (δ*(t+s))) := by
    funext s
    change C.chart ((g p (δ*t))⁻¹*g p (δ*t+δ*s)) =
      C.chart ((g p (δ*t))⁻¹*g p (δ*(t+s)))
    rw [mul_add]
  rw [hEq] at he
  exact he

#check oneParamActualChartProduct_hasFDerivAt_dot
#print axioms oneParamActualChartProduct_hasFDerivAt_dot
#check oneParamActualProductIncrement_hasDerivAt_dot
#print axioms oneParamActualProductIncrement_hasDerivAt_dot
#check oneParamActualConjugatedIncrement_hasDerivAt_dot
#print axioms oneParamActualConjugatedIncrement_hasDerivAt_dot
#check oneParamActualInverseIncrement_hasDerivAt_dot
#print axioms oneParamActualInverseIncrement_hasDerivAt_dot
#check oneParamActualProduct_leftIncrement_hasDerivAt_dot
#print axioms oneParamActualProduct_leftIncrement_hasDerivAt_dot
#check oneParamActualInverse_leftIncrement_hasDerivAt_dot
#print axioms oneParamActualInverse_leftIncrement_hasDerivAt_dot
#check oneParamActualRightIncrement_hasDerivAt_dot
#print axioms oneParamActualRightIncrement_hasDerivAt_dot
#check oneParamActualScaledLine_leftIncrement_hasDerivAt_dot
#print axioms oneParamActualScaledLine_leftIncrement_hasDerivAt_dot

end Wigner.Supplement51.Parametric
