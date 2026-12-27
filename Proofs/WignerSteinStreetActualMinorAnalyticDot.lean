module
public import WignerSteinStreetActualMinorUniformJetsDot
public import Mathlib.Analysis.Analytic.IteratedFDeriv

@[expose] public section
/-! The compact normalized model is genuinely real analytic, since
its only denominators are strictly positive polynomials. This
strengthens the previous C∞ source interface solely to obtain
symmetry of every actual iterated derivative via Mathlib. No
analyticity of a chosen max-volume frame is asserted. -/
noncomputable section
namespace WignerPaperISteinStreet
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 8192
open Matrix NormedSpace
open scoped Matrix Matrix.Norms.Operator BigOperators

theorem steinU_analytic_dot : ContDiff ℝ ω u := by
  unfold u den
  exact (contDiff_const.sub (contDiff_id.pow 2)).div
    (contDiff_const.add (contDiff_id.pow 2)) (fun x=>by positivity)

theorem steinA0_analytic_dot : ContDiff ℝ ω a0 := by
  unfold a0 den
  exact contDiff_const.div (contDiff_const.add (contDiff_id.pow 2)) (fun x=>by positivity)

theorem matrix_analytic_of_entries_dot {E0:Type*} [NormedAddCommGroup E0] [NormedSpace ℝ E0]
    {f:E0→M5} (h:∀ i j,ContDiff ℝ ω (fun x=>f x i j)) : ContDiff ℝ ω f := by
  rw [show f=(fun x=>∑ i:Fin 5,∑ j:Fin 5,f x i j • oneEntry i j) by
    funext x;exact matrix_expansion (f x)]
  exact ContDiff.sum (fun i _=>ContDiff.sum (fun j _=>(h i j).smul contDiff_const))

theorem matrix_entry_analytic_dot {E0:Type*} [NormedAddCommGroup E0] [NormedSpace ℝ E0]
    {f:E0→M5} (hf:ContDiff ℝ ω f) (i j:Fin 5) :
    ContDiff ℝ ω (fun x=>f x i j) :=
  (entryLinear i j).toContinuousLinearMap.contDiff.comp hf

theorem det_analytic_of_matrix_dot {E0:Type*} [NormedAddCommGroup E0] [NormedSpace ℝ E0]
    {f:E0→M5} (hf:ContDiff ℝ ω f) :
    ContDiff ℝ ω (fun x=>(f x).det) := by
  simp_rw [Matrix.det_apply']
  exact ContDiff.sum (fun σ _=>
    contDiff_const.mul (contDiff_prod (fun i _=>matrix_entry_analytic_dot hf (σ i) i)))

section Joint
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem den_analytic_dot {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f:F→ℝ} (hf:ContDiff ℝ ω f) : ContDiff ℝ ω (fun p=>den (f p)) := by
  exact contDiff_const.add (hf.pow 2)

theorem normalizedHalfAd_analytic_dot {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A0:F→M5} {h r y:F→ℝ} (hA:ContDiff ℝ ω A0) (hh:ContDiff ℝ ω h)
    (hr:ContDiff ℝ ω r) (hy:ContDiff ℝ ω y) :
    ContDiff ℝ ω (fun p=>normalizedHalfAdDot (A0 p) (h p) (r p) (y p)) := by
  have hd:=den_analytic_dot (hh.mul hy)
  have hc1:ContDiff ℝ ω (fun p=>halfAdCoeff1Dot (h p) (r p) (y p)):=
    (hr.mul hy).div (contDiff_const.mul hd) (fun p=>by positivity [den_pos (h p*y p)])
  have hc2:ContDiff ℝ ω (fun p=>halfAdCoeff2Dot (h p) (r p) (y p)):=
    ((hr.mul hy).pow 2).div (contDiff_const.mul hd) (fun p=>by positivity [den_pos (h p*y p)])
  exact (contDiff_const.add (hc1.smul hA)).add (hc2.smul (hA.mul hA))

theorem normalizedCayleyAd_analytic_dot {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A0:F→M5} {d r x:F→ℝ} (hA:ContDiff ℝ ω A0) (hd:ContDiff ℝ ω d)
    (hr:ContDiff ℝ ω r) (hx:ContDiff ℝ ω x) :
    ContDiff ℝ ω (fun p=>normalizedCayleyAdDot (A0 p) (d p) (r p) (x p)) := by
  have hu:=steinU_analytic_dot.comp (hd.mul hx)
  have ha:=steinA0_analytic_dot.comp (hd.mul hx)
  have hc1:ContDiff ℝ ω (fun p=>cayleyAdCoeff1Dot (d p) (r p) (x p)):=
    (((hu.mul (hr.mul hx)).mul ha).div_const 2)
  have hc2:ContDiff ℝ ω (fun p=>cayleyAdCoeff2Dot (d p) (r p) (x p)):=
    (((hr.mul hx).mul ha).pow 2).div_const 8
  exact (contDiff_const.add (hc1.smul hA)).add (hc2.smul (hA.mul hA))

theorem normalizedGammaAd_analytic_dot {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {AX AY:F→M5} {d h r s x y:F→ℝ}
    (hAX:ContDiff ℝ ω AX) (hAY:ContDiff ℝ ω AY)
    (hd:ContDiff ℝ ω d) (hh:ContDiff ℝ ω h) (hr:ContDiff ℝ ω r)
    (hs:ContDiff ℝ ω s) (hx:ContDiff ℝ ω x) (hy:ContDiff ℝ ω y) :
    ContDiff ℝ ω (fun p=>normalizedGammaAdDot (AX p) (AY p) (d p) (h p)
      (r p) (s p) (x p) (y p)) := by
  have hY:=normalizedHalfAd_analytic_dot hAY hh hs hy
  exact (hY.mul (normalizedCayleyAd_analytic_dot hAX hd hr hx)).mul hY


theorem partialCoeffX_analytic_dot {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {δ η x y:F→ℝ} (hd:ContDiff ℝ ω δ) (hh:ContDiff ℝ ω η)
    (hx:ContDiff ℝ ω x) (hy:ContDiff ℝ ω y) (k:GI) :
    ContDiff ℝ ω (fun p=>partialCoeffX (δ p) (η p) (x p) (y p) k) := by
  have hA:=steinA0_analytic_dot.comp (hd.mul hx)
  have hB:ContDiff ℝ ω (fun p=>b0 (η p*y p)):=
    contDiff_const.div (den_analytic_dot (hh.mul hy)) (fun p=>(den_pos _).ne')
  have hD:=den_analytic_dot (hd.mul hx)
  fin_cases k
  · exact contDiff_const
  · exact contDiff_const
  · exact (hx.pow 2).div hD (fun p=>(den_pos _).ne')
  · exact contDiff_const
  · exact hy.mul (hA.neg.mul hB)
  · exact (hy.pow 2).mul ((contDiff_const.mul hA).mul hB)
  · exact contDiff_const

theorem partialCoeffY_analytic_dot {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e:ℝ) {δ η x y:F→ℝ} (hd:ContDiff ℝ ω δ) (hh:ContDiff ℝ ω η)
    (hx:ContDiff ℝ ω x) (hy:ContDiff ℝ ω y) (k:GI) :
    ContDiff ℝ ω (fun p=>partialCoeffY e (δ p) (η p) (x p) (y p) k) := by
  let X:=fun p=>δ p*x p
  let Y:=fun p=>η p*y p
  have hX:ContDiff ℝ ω X:=hd.mul hx
  have hY:ContDiff ℝ ω Y:=hh.mul hy
  have hAX:=steinA0_analytic_dot.comp hX
  have hBY:ContDiff ℝ ω (fun p=>b0 (Y p)):=
    contDiff_const.div (den_analytic_dot hY) (fun p=>(den_pos _).ne')
  have hUX:=steinU_analytic_dot.comp hX
  have hUY:=steinU_analytic_dot.comp hY
  have hq11:ContDiff ℝ ω (fun p=>q11 e (X p) (Y p)):=by
    unfold q11
    exact (((hBY.mul hUX).mul hAX).mul hUY).add
      ((((((contDiff_const.mul contDiff_const).mul hX).mul hY).mul (hBY.pow 2))).mul (hAX.pow 2))
  have hq12:ContDiff ℝ ω (fun p=>q12 e (X p) (Y p)):=by
    unfold q12
    exact (((contDiff_const.mul (hBY.pow 2)).mul hUX).mul hAX).add
      ((((((contDiff_const.mul contDiff_const).mul hX).mul hY).mul (hBY.pow 2))).mul (hAX.pow 2))
  have hq21:ContDiff ℝ ω (fun p=>q21 (X p) (Y p)):=by
    unfold q21
    exact (contDiff_const.mul hBY).mul (hAX.pow 2)
  fin_cases k
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact (hy.pow 2).div (den_analytic_dot hY) (fun p=>(den_pos _).ne')
  · exact hx.mul hq11
  · exact (hx.mul hy).mul hq12
  · exact (hx.pow 2).mul hq21

theorem normalizedPartialX_analytic_dot {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C:F→GenCoordDataDot} {δ η r s x y:F→ℝ}
    (hC:ContDiff ℝ ω C) (hd:ContDiff ℝ ω δ) (hh:ContDiff ℝ ω η)
    (hr:ContDiff ℝ ω r) (hs:ContDiff ℝ ω s)
    (hx:ContDiff ℝ ω x) (hy:ContDiff ℝ ω y) :
    ContDiff ℝ ω (fun p=>normalizedPartialXDot (C p) (δ p) (η p) (r p) (s p) (x p) (y p)) :=
  hr.smul (ContDiff.sum fun k _=>
    (partialCoeffX_analytic_dot hd hh (hr.mul hx) (hs.mul hy) k).smul
      (contDiff_pi.mp hC k))

theorem normalizedPartialY_analytic_dot {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e:ℝ) {C:F→GenCoordDataDot} {δ η r s x y:F→ℝ}
    (hC:ContDiff ℝ ω C) (hd:ContDiff ℝ ω δ) (hh:ContDiff ℝ ω η)
    (hr:ContDiff ℝ ω r) (hs:ContDiff ℝ ω s)
    (hx:ContDiff ℝ ω x) (hy:ContDiff ℝ ω y) :
    ContDiff ℝ ω (fun p=>normalizedPartialYDot e (C p) (δ p) (η p) (r p) (s p) (x p) (y p)) :=
  hs.smul (ContDiff.sum fun k _=>
    (partialCoeffY_analytic_dot e hd hh (hr.mul hx) (hs.mul hy) k).smul
      (contDiff_pi.mp hC k))


theorem normalizedSpecWordDirection_analytic_dot {F:Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e:ℝ)
    {C:F→GenCoordDataDot} {AX AY:F→M5} {δ η:F→ℝ}
    {d h r s:Bool→F→ℝ} {p v:F→E}
    (hC:ContDiff ℝ ω C) (hAX:ContDiff ℝ ω AX) (hAY:ContDiff ℝ ω AY)
    (hδ:ContDiff ℝ ω δ) (hη:ContDiff ℝ ω η)
    (hd:∀ i,ContDiff ℝ ω (d i)) (hh:∀ i,ContDiff ℝ ω (h i))
    (hr:∀ i,ContDiff ℝ ω (r i)) (hs:∀ i,ContDiff ℝ ω (s i))
    (hp:ContDiff ℝ ω p) (hv:ContDiff ℝ ω v)
    (l:List (ScalarFactorSpecDot E)) :
    ContDiff ℝ ω (fun z=>normalizedSpecWordDirectionDot e (C z) (AX z) (AY z)
      (δ z) (η z) (fun i=>d i z) (fun i=>h i z) (fun i=>r i z) (fun i=>s i z)
      (p z) (v z) l) := by
  induction l with
  | nil=>exact contDiff_const
  | cons a l ih=>
    have hP:=a.extract.contDiff.comp hp
    have hV:=a.extract.contDiff.comp hv
    have hX:=normalizedPartialX_analytic_dot hC hδ hη (hr a.second) (hs a.second)
      (contDiff_fst.comp hP) (contDiff_snd.comp hP)
    have hY:=normalizedPartialY_analytic_dot e hC hδ hη (hr a.second) (hs a.second)
      (contDiff_fst.comp hP) (contDiff_snd.comp hP)
    have hA:=normalizedGammaAd_analytic_dot hAX hAY (hd a.second) (hh a.second)
      (hr a.second) (hs a.second) (contDiff_fst.comp hP) (contDiff_snd.comp hP)
    have hAV:ContDiff ℝ ω (fun z=>(normalizedSpecAdDot (AX z) (AY z)
        (fun i=>d i z) (fun i=>h i z) (fun i=>r i z) (fun i=>s i z) (p z) a)*ᵥ
        normalizedSpecWordDirectionDot e (C z) (AX z) (AY z) (δ z) (η z)
          (fun i=>d i z) (fun i=>h i z) (fun i=>r i z) (fun i=>s i z) (p z) (v z) l):=
      (((matrixMulVecCLM.toContinuousLinearMap.contDiff).comp hA).clm_apply ih)
    exact (((contDiff_fst.comp hV).smul hX).add ((contDiff_snd.comp hV).smul hY)).add hAV


theorem minorModel_analytic_dot (e:ℝ) :
    ContDiff ℝ ω (Function.uncurry (minorModelDot e)) := by
  apply matrix_analytic_of_entries_dot
  intro i j
  have hC:ContDiff ℝ ω (fun z:MinorDataDot×FullParam=>z.1.1):=contDiff_fst.comp contDiff_fst
  have hA:ContDiff ℝ ω (fun z:MinorDataDot×FullParam=>z.1.2.1):=by fun_prop
  have hS:ContDiff ℝ ω (fun z:MinorDataDot×FullParam=>z.1.2.2.1):=by fun_prop
  have hR:ContDiff ℝ ω (fun z:MinorDataDot×FullParam=>z.1.2.2.2.1):=by fun_prop
  have hV:ContDiff ℝ ω (fun z:MinorDataDot×FullParam=>z.1.2.2.2.2):=by fun_prop
  let projA:=fun k:Fin 2=>contDiff_pi.mp hA k
  let projS:=fun k:Fin 5=>contDiff_pi.mp hS k
  let projR:=fun k:Fin 4=>fun b:Bool=>
    contDiff_pi.mp
      (contDiff_pi.mp hR k) b
  let projV:=contDiff_pi.mp hV j
  have H:=normalizedSpecWordDirection_analytic_dot e hC (projA 0) (projA 1)
    (projS 0) (projS 1) (projR 0) (projR 1) (projR 2) (projR 3)
    contDiff_snd projV fullSpecsDot
  exact contDiff_pi.mp H i


end Joint

theorem minorModelDet_analytic_dot (e:ℝ) :
    ContDiff ℝ ω (fun q:MinorDataDot×FullParam=>(minorModelDot e q.1 q.2).det) :=
  det_analytic_of_matrix_dot (minorModel_analytic_dot e)

private theorem section_analytic_right {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : X × Y → ℝ)
    (hf : ContDiff ℝ ω F) (x : X) : ContDiff ℝ ω (fun y => F (x,y)) :=
  hf.comp ((contDiff_const (c:=x)).prodMk contDiff_id)

theorem minorModelDet_section_analytic_dot (e:ℝ) (D:MinorDataDot) :
    ContDiff ℝ ω (fun p=>(minorModelDot e D p).det) :=
  section_analytic_right (fun q:MinorDataDot×FullParam => (minorModelDot e q.1 q.2).det) (minorModelDet_analytic_dot e) D

theorem actualFullMinorDet_analytic_dot (e δj ηj δk ηk:ℝ) (pick:Fin 5→GI) :
    ContDiff ℝ ω (fun p=>(actualFullMinorDot e δj ηj δk ηk pick p).det) := by
  rw [actualFullMinor_model_dot]
  exact minorModelDet_section_analytic_dot e (actualMinorDataDot e δj ηj δk ηk pick)

#print axioms minorModelDet_section_analytic_dot
#print axioms actualFullMinorDet_analytic_dot
end WignerPaperISteinStreet
