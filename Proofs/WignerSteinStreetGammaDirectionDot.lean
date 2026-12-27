module
public import WignerSteinStreetNormalizedDirectPartialFieldsDot

@[expose] public section
/-! The literal symmetric Cayley factor is smooth in both parameters
and its right Maurer-Cartan derivative in any direction is the exact
sum of the two physical partial fields. This is the geometry input
for the actual finite full-word tangent determinant. -/
noncomputable section
namespace WignerPaperISteinStreet
open Matrix NormedSpace
open scoped Matrix Matrix.Norms.Operator BigOperators ContDiff

theorem symmetric_rational_dot (e x y:ℝ) :
    symmetric e x y=(den y)⁻¹ •
      (halfNumerator e y*cx e x*halfNumerator e y) := by
  rw [symmetric,half_eq,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,←sq,h0_sq]

theorem cx_contDiff_dot (e:ℝ) : ContDiff ℝ ∞ (cx e) := by
  have hv:ContDiff ℝ ∞ v:=
    (contDiff_const.mul contDiff_id).div (den_contDiff_dot contDiff_id)
      (fun x=>(den_pos x).ne')
  exact (u_smooth.smul contDiff_const).add (hv.smul contDiff_const)

theorem gamma_contDiff_dot (e d h:ℝ) :
    ContDiff ℝ ∞ (fun z:ℝ×ℝ=>gamma e d h z.1 z.2) := by
  have hX:ContDiff ℝ ∞ (fun z:ℝ×ℝ=>d*z.1):=contDiff_const.mul contDiff_fst
  have hY:ContDiff ℝ ∞ (fun z:ℝ×ℝ=>h*z.2):=contDiff_const.mul contDiff_snd
  have hN:ContDiff ℝ ∞ (fun z:ℝ×ℝ=>halfNumerator e (h*z.2)):=
    contDiff_const.add (hY.smul contDiff_const)
  have hD:ContDiff ℝ ∞ (fun z:ℝ×ℝ=>(den (h*z.2))⁻¹):=
    (den_contDiff_dot hY).inv (fun z=>(den_pos _).ne')
  simp_rw [gamma,symmetric_rational_dot]
  exact (hD.smul ((hN.mul ((cx_contDiff_dot e).comp hX)).mul hN)).prodMk (hX.prodMk hY)

theorem gamma_partialX_hasDeriv_dot (e d h x y:ℝ) :
    HasDerivAt (fun s=>gamma e d h s y)
      (actualRightTangentDot (gamma e d h x y) (physicalPartialXDot e d h x y)) x := by
  have hd:HasDerivAt (fun s:ℝ=>d*s) d x:=
    by simpa using (hasDerivAt_id x).const_mul d
  have hA:=symmetricX_hasDeriv e (d*x) (h*y)
  have hC:=hA.scomp x hd
  have hLog:=actual_partialXLog e (d*x) (h*y)
  rw [hA.deriv] at hLog
  have hD:half e (h*y)*cxPrime e (d*x)*half e (h*y)=
      partialXLog e (d*x) (h*y)*symmetric e (d*x) (h*y) := by
    rw [←hLog, mul_assoc _ (symmetric _ _ _) (symmetric _ _ _),symmetric_inv',mul_one]
  rw [hD] at hC
  have hB:HasDerivAt (fun s:ℝ=>(d*s,h*y)) (d,0) x:=
    hd.prodMk (hasDerivAt_const x (h*y))
  simpa only [gamma,actualRightTangent_apply_dot,physicalPartialXDot,Prod.smul_fst,
    Prod.smul_snd,smul_mul_assoc,Function.comp_def,smul_eq_mul,mul_one,mul_zero,
    Prod.smul_mk] using! hC.prodMk hB

theorem gamma_partialY_hasDeriv_dot (e d h x y:ℝ) :
    HasDerivAt (fun s=>gamma e d h x s)
      (actualRightTangentDot (gamma e d h x y) (physicalPartialYDot e d h x y)) y := by
  have hd:HasDerivAt (fun s:ℝ=>h*s) h y:=
    by simpa using (hasDerivAt_id y).const_mul h
  have hA:=symmetricY_hasDeriv e (d*x) (h*y)
  have hC:=hA.scomp y hd
  have hLog:=actual_partialYLog e (d*x) (h*y)
  rw [hA.deriv] at hLog
  have hD:halfPrime e (h*y)*cx e (d*x)*half e (h*y)+
      half e (h*y)*cx e (d*x)*halfPrime e (h*y)=
      partialYLog e (d*x) (h*y)*symmetric e (d*x) (h*y) := by
    rw [←hLog, mul_assoc _ (symmetric _ _ _) (symmetric _ _ _),symmetric_inv',mul_one]
  rw [hD] at hC
  have hB:HasDerivAt (fun s:ℝ=>(d*x,h*s)) (0,h) y:=
    (hasDerivAt_const y (d*x)).prodMk hd
  simpa only [gamma,actualRightTangent_apply_dot,physicalPartialYDot,Prod.smul_fst,
    Prod.smul_snd,smul_mul_assoc,Function.comp_def,smul_eq_mul,mul_one,mul_zero,
    Prod.smul_mk] using! hC.prodMk hB

/-- The ordinary Fréchet derivative in every parameter direction,
with independently scaled axes. -/
theorem gamma_fderiv_right_dot (e d h:ℝ) (p v:ℝ×ℝ) :
    fderiv ℝ (fun z:ℝ×ℝ=>gamma e d h z.1 z.2) p v=
      actualRightTangentDot (gamma e d h p.1 p.2)
        (v.1 • physicalPartialXDot e d h p.1 p.2+
          v.2 • physicalPartialYDot e d h p.1 p.2) := by
  let G:=fun z:ℝ×ℝ=>gamma e d h z.1 z.2
  let D:=fderiv ℝ G p
  have hG:HasFDerivAt G D p:=((gamma_contDiff_dot e d h).differentiable (by norm_num) p).hasFDerivAt
  have hX0:HasDerivAt (fun s:ℝ=>(s,p.2)) (1,0) p.1:=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hY0:HasDerivAt (fun s:ℝ=>(p.1,s)) (0,1) p.2:=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hX:= (hG.comp_hasDerivAt p.1 hX0).deriv
  have hY:= (hG.comp_hasDerivAt p.2 hY0).deriv
  have hDX:D (1,0)=actualRightTangentDot (G p) (physicalPartialXDot e d h p.1 p.2):=
    hX.symm.trans (gamma_partialX_hasDeriv_dot e d h p.1 p.2).deriv
  have hDY:D (0,1)=actualRightTangentDot (G p) (physicalPartialYDot e d h p.1 p.2):=
    hY.symm.trans (gamma_partialY_hasDeriv_dot e d h p.1 p.2).deriv
  have hv:v=v.1 • ((1,0):ℝ×ℝ)+v.2 • ((0,1):ℝ×ℝ):=by
    apply Prod.ext <;> simp
  change D v=_
  calc
    D v=D (v.1 • ((1,0):ℝ×ℝ)+v.2 • ((0,1):ℝ×ℝ)):=congrArg D hv
    _= _:=by rw [map_add,map_smul,map_smul,hDX,hDY,map_add,map_smul,map_smul]

theorem gamma_direction_right_dot (e d h:ℝ) (p v:ℝ×ℝ) :
    RightVelocityWithinAt (fun s:ℝ=>gamma e d h (p.1+s*v.1) (p.2+s*v.2))
      (v.1 • physicalPartialXDot e d h p.1 p.2+
        v.2 • physicalPartialYDot e d h p.1 p.2) Set.univ 0 := by
  let G:=fun z:ℝ×ℝ=>gamma e d h z.1 z.2
  let H:=fun s:ℝ=>(p.1+s*v.1,p.2+s*v.2)
  have hH:HasDerivAt H v 0:=by
    simpa [H] using (((hasDerivAt_id (0:ℝ)).mul_const v.1).const_add p.1).prodMk
      (((hasDerivAt_id (0:ℝ)).mul_const v.2).const_add p.2)
  have hG:HasFDerivAt G (fderiv ℝ G p) p:=
    ((gamma_contDiff_dot e d h).differentiable (by norm_num) p).hasFDerivAt
  have hD:HasDerivAt (G∘H) (fderiv ℝ G p v) 0:=
    hG.comp_hasDerivAt_of_eq 0 hH (by simp [H])
  rw [gamma_fderiv_right_dot] at hD
  exact ⟨by simpa [G,H,Function.comp_def,actualRightTangent_apply_dot] using! (HasDerivAt.hasDerivWithinAt (s:=Set.univ) hD.fst),
    by simpa [G,H,Function.comp_def,actualRightTangent_apply_dot] using! (HasDerivAt.hasDerivWithinAt (s:=Set.univ) hD.snd)⟩

#print axioms symmetric_rational_dot
#print axioms gamma_contDiff_dot
#print axioms gamma_partialX_hasDeriv_dot
#print axioms gamma_partialY_hasDeriv_dot
#print axioms gamma_fderiv_right_dot
#print axioms gamma_direction_right_dot
end WignerPaperISteinStreet
