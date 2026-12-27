module
public import WignerSteinStreetTangentLoopsDot

@[expose] public section

/-! Actual finite-type jets of the pure and commutator loops. Each
loop is identically the group identity at s=0, for every auxiliary u.
The indicated derivative of its s-tangent is a nonzero universal
multiple of one of the seven scaled generators. -/
noncomputable section
namespace WignerPaperISteinStreet
open Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff

theorem pureX_tangent (e δ η : ℝ) :
    tangent (pureX e δ) = scaledGen e δ η 0 := by
  unfold tangent pureX
  have h : HasDerivAt (fun t : ℝ => cx e (δ*t)) (δ • cxPrime e 0) 0 := by
    simpa only [zero_add,mul_zero] using cx_affine_deriv e δ 0
  have hd : deriv (fun t : ℝ=>δ*t) 0=δ := by simp
  simp [h.deriv,hd,cxPrime_zero,scaledGen,gen,degree,X1,smul_smul]

theorem pureY_tangent (e δ η : ℝ) :
    tangent (pureY e η) = scaledGen e δ η 1 := by
  unfold tangent pureY
  have h : HasDerivAt (fun t : ℝ => cy e (η*t)) (η • cyPrime e 0) 0 := by
    simpa only [zero_add,mul_zero] using cy_affine_deriv e η 0
  have hd : deriv (fun t : ℝ=>η*t) 0=η := by simp
  simp [h.deriv,hd,cyPrime_zero,scaledGen,gen,degree,Y1,smul_smul]

def tangentLoop (e δ η : ℝ) (i : GI) (s u : ℝ) : Aug :=
  match i.val with
  | 0 => pureX e δ s
  | 1 => pureY e η s
  | 2 => thirdXLoop e δ s u
  | 3 => thirdYLoop e η s u
  | 4 => loopYX e δ η s u
  | 5 => loopYX e δ η s u
  | _ => loopXY e δ η s u
def jetOrder (i : GI) : ℕ := ![0,0,2,2,1,2,2] i
def jetFactor (i : GI) : ℝ := ![1,1,2,2,-4,-32,-32] i

theorem tangentLoop_zero (e δ η : ℝ) (i : GI) (u : ℝ) :
    tangentLoop e δ η i 0 u = groupOne := by
  fin_cases i <;>
    simp [tangentLoop,pureX,pureY,groupOne,cx_zero,cy_zero,thirdX_zero,thirdY_zero,loopYX_zero,loopXY_zero]

def lcoef (k t : ℝ) : ℝ := 2*t*u (k*t)*a0 (k*t)
def qcoef (k t : ℝ) : ℝ := 4*t^2*(a0 (k*t))^2
def tcoef (k t : ℝ) : ℝ := t^2/den (k*t)

theorem u_smooth : ContDiff ℝ ∞ u := by
  unfold u den
  fun_prop (disch := intro x; positivity)

theorem a0_smooth : ContDiff ℝ ∞ a0 := by
  unfold a0 den
  fun_prop (disch := intro x; positivity)

theorem lcoef_smooth (k : ℝ) : ContDiff ℝ ∞ (lcoef k) := by
  unfold lcoef
  have hu := u_smooth.comp (show ContDiff ℝ ∞ (fun t : ℝ => k*t) by fun_prop)
  have ha := a0_smooth.comp (show ContDiff ℝ ∞ (fun t : ℝ => k*t) by fun_prop)
  simpa [Function.comp_def] using
    ((show ContDiff ℝ ∞ (fun t : ℝ => 2*t) by fun_prop).mul hu).mul ha

theorem qcoef_smooth (k : ℝ) : ContDiff ℝ ∞ (qcoef k) := by
  unfold qcoef a0 den
  fun_prop (disch := intro x; positivity)

theorem tcoef_smooth (k : ℝ) : ContDiff ℝ ∞ (tcoef k) := by
  unfold tcoef den
  fun_prop (disch := intro x; positivity)

theorem a0_deriv (x : ℝ) :
    HasDerivAt a0 (-4*x/(den x)^2) x := by
  have h := (hasDerivAt_const x (2:ℝ)).div (den_deriv x) (den_pos x).ne'
  convert h using 1
  · rfl
  · ring

theorem u_a0_comp_even_jet (k : ℝ) :
    deriv (fun t : ℝ => u (k*t)*a0 (k*t)) 0 = 0 := by
  have h0 : HasDerivAt (fun t : ℝ => k*t) k 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_mul k
  have hu : HasDerivAt u (0:ℝ) (k*0) := by simpa [den] using u_deriv 0
  have ha : HasDerivAt a0 (0:ℝ) (k*0) := by simpa [den] using a0_deriv 0
  have hu1 : HasDerivAt (fun t:ℝ=>u (k*t)) 0 0 := by
    simpa only [Function.comp_def,zero_mul] using hu.comp 0 h0
  have ha1 : HasDerivAt (fun t:ℝ=>a0 (k*t)) 0 0 := by
    simpa only [Function.comp_def,zero_mul] using ha.comp 0 h0
  have H : HasDerivAt (fun t:ℝ=>u (k*t)*a0 (k*t))
      ((0:ℝ)*a0 (k*0)+u (k*0)*0) 0 := hu1.mul ha1
  exact H.deriv.trans (by ring)

theorem tcoef_jet2 (k : ℝ) : iteratedDeriv 2 (tcoef k) 0 = 2 := by
  let f : ℝ → ℝ := fun t => (den (k*t))⁻¹
  have hf : ContDiffAt ℝ 2 f 0 := by
    unfold f den
    fun_prop (disch := positivity)
  rw [show tcoef k = fun t => t^2*f t by funext t; rfl]
  rw [iteratedDeriv_fun_mul (show ContDiffAt ℝ 2 (fun t : ℝ => t^2) 0 by fun_prop) hf]
  norm_num [Finset.sum_range_succ,iteratedDeriv_fun_pow_zero,iteratedDeriv_zero,f,den]

theorem qcoef_jet1 (k : ℝ) : iteratedDeriv 1 (qcoef k) 0 = 0 := by
  let f : ℝ → ℝ := fun t => 4*(a0 (k*t))^2
  have hf : ContDiffAt ℝ 1 f 0 := by
    unfold f a0 den
    fun_prop (disch := positivity)
  rw [show qcoef k = fun t => t^2*f t by funext t; unfold qcoef f; ring]
  rw [iteratedDeriv_fun_mul (show ContDiffAt ℝ 1 (fun t : ℝ => t^2) 0 by fun_prop) hf]
  norm_num [Finset.sum_range_succ,iteratedDeriv_fun_pow_zero]

theorem qcoef_jet2 (k : ℝ) : iteratedDeriv 2 (qcoef k) 0 = 32 := by
  let f : ℝ → ℝ := fun t => 4*(a0 (k*t))^2
  have hf : ContDiffAt ℝ 2 f 0 := by
    unfold f a0 den
    fun_prop (disch := positivity)
  rw [show qcoef k = fun t => t^2*f t by funext t; unfold qcoef f; ring]
  rw [iteratedDeriv_fun_mul (show ContDiffAt ℝ 2 (fun t : ℝ => t^2) 0 by fun_prop) hf]
  norm_num [Finset.sum_range_succ,iteratedDeriv_fun_pow_zero,iteratedDeriv_zero,f,a0,den]

theorem lcoef_jet1 (k : ℝ) : iteratedDeriv 1 (lcoef k) 0 = 4 := by
  let f : ℝ → ℝ := fun t => 2*u (k*t)*a0 (k*t)
  have hf : ContDiffAt ℝ 1 f 0 := by
    unfold f u a0 den
    fun_prop (disch := positivity)
  rw [show lcoef k = fun t => t*f t by funext t; unfold lcoef f; ring]
  rw [iteratedDeriv_fun_mul (show ContDiffAt ℝ 1 (fun t : ℝ => t) 0 by fun_prop) hf]
  norm_num [Finset.sum_range_succ,iteratedDeriv_fun_id_zero,iteratedDeriv_zero,f,u,a0,den]

theorem lcoef_jet2 (k : ℝ) : iteratedDeriv 2 (lcoef k) 0 = 0 := by
  let f : ℝ → ℝ := fun t => 2*(u (k*t)*a0 (k*t))
  have hf : ContDiffAt ℝ 2 f 0 := by
    unfold f u a0 den
    fun_prop (disch := positivity)
  have hfd : iteratedDeriv 1 f 0 = 0 := by
    rw [iteratedDeriv_one]
    change deriv (fun t:ℝ=>2*(u (k*t)*a0 (k*t))) 0=0
    rw [deriv_const_mul_field,u_a0_comp_even_jet,mul_zero]
  rw [show lcoef k = fun t => t*f t by funext t; unfold lcoef f; ring]
  rw [iteratedDeriv_fun_mul (show ContDiffAt ℝ 2 (fun t : ℝ => t) 0 by fun_prop) hf]
  norm_num [Finset.sum_range_succ,iteratedDeriv_fun_id_zero,hfd]

theorem thirdX_tangent_jet (e δ η : ℝ) :
    iteratedDeriv 2 (fun u => tangent (fun s => thirdXLoop e δ s u)) 0 =
      (2:ℝ) • scaledGen e δ η 2 := by
  rw [show (fun u=>tangent (fun s=>thirdXLoop e δ s u))=
    (fun u=>tcoef δ u • scaledGen e δ η 2) by
      funext u; exact thirdX_tangent e δ η u]
  rw [iteratedDeriv_smul_const ((tcoef_smooth δ).contDiffAt.of_le (by simp)) (scaledGen e δ η 2),tcoef_jet2]

theorem thirdY_tangent_jet (e δ η : ℝ) :
    iteratedDeriv 2 (fun u => tangent (fun s => thirdYLoop e η s u)) 0 =
      (2:ℝ) • scaledGen e δ η 3 := by
  rw [show (fun u=>tangent (fun s=>thirdYLoop e η s u))=
    (fun u=>tcoef η u • scaledGen e δ η 3) by
      funext u; exact thirdY_tangent e δ η u]
  rw [iteratedDeriv_smul_const ((tcoef_smooth η).contDiffAt.of_le (by simp)) (scaledGen e δ η 3),tcoef_jet2]

theorem loopYX_tangent_jet1 (e δ η : ℝ) :
    iteratedDeriv 1 (fun u => tangent (fun s => loopYX e δ η s u)) 0 =
      (-4:ℝ) • scaledGen e δ η 4 := by
  rw [show (fun u=>tangent (fun s=>loopYX e δ η s u))=
    (fun u=>(-(lcoef η u)) • scaledGen e δ η 4-qcoef η u • scaledGen e δ η 5) by
      funext u; rw [loopYX_tangent]; unfold lcoef qcoef; module]
  have hL : ContDiffAt ℝ 1 (fun u=>-(lcoef η u)) 0 :=
    ((lcoef_smooth η).neg.contDiffAt).of_le (by simp)
  have hQ : ContDiffAt ℝ 1 (qcoef η) 0 := (qcoef_smooth η).contDiffAt.of_le (by simp)
  have hLF : ContDiffAt ℝ 1 (fun u=>-(lcoef η u) • scaledGen e δ η 4) 0 :=
    hL.smul contDiffAt_const
  have hQF : ContDiffAt ℝ 1 (fun u=>qcoef η u • scaledGen e δ η 5) 0 :=
    hQ.smul contDiffAt_const
  rw [iteratedDeriv_fun_sub hLF hQF,
    iteratedDeriv_smul_const hL,iteratedDeriv_smul_const hQ]
  simp [lcoef_jet1,qcoef_jet1]

theorem loopYX_tangent_jet2 (e δ η : ℝ) :
    iteratedDeriv 2 (fun u => tangent (fun s => loopYX e δ η s u)) 0 =
      (-32:ℝ) • scaledGen e δ η 5 := by
  rw [show (fun u=>tangent (fun s=>loopYX e δ η s u))=
    (fun u=>(-(lcoef η u)) • scaledGen e δ η 4-qcoef η u • scaledGen e δ η 5) by
      funext u; rw [loopYX_tangent]; unfold lcoef qcoef; module]
  have hL : ContDiffAt ℝ 2 (fun u=>-(lcoef η u)) 0 :=
    ((lcoef_smooth η).neg.contDiffAt).of_le (by simp)
  have hQ : ContDiffAt ℝ 2 (qcoef η) 0 := (qcoef_smooth η).contDiffAt.of_le (by simp)
  have hLF : ContDiffAt ℝ 2 (fun u=>-(lcoef η u) • scaledGen e δ η 4) 0 :=
    hL.smul contDiffAt_const
  have hQF : ContDiffAt ℝ 2 (fun u=>qcoef η u • scaledGen e δ η 5) 0 :=
    hQ.smul contDiffAt_const
  rw [iteratedDeriv_fun_sub hLF hQF,
    iteratedDeriv_smul_const hL,iteratedDeriv_smul_const hQ]
  simp [lcoef_jet2,qcoef_jet2,neg_smul]

theorem loopXY_tangent_jet2 (e δ η : ℝ) :
    iteratedDeriv 2 (fun u => tangent (fun s => loopXY e δ η s u)) 0 =
      (-32:ℝ) • scaledGen e δ η 6 := by
  rw [show (fun u=>tangent (fun s=>loopXY e δ η s u))=
    (fun u=>lcoef δ u • scaledGen e δ η 4-qcoef δ u • scaledGen e δ η 6) by
      funext u; rw [loopXY_tangent]; unfold lcoef qcoef; module]
  have hL : ContDiffAt ℝ 2 (lcoef δ) 0 := (lcoef_smooth δ).contDiffAt.of_le (by simp)
  have hQ : ContDiffAt ℝ 2 (qcoef δ) 0 := (qcoef_smooth δ).contDiffAt.of_le (by simp)
  have hLF : ContDiffAt ℝ 2 (fun u=>lcoef δ u • scaledGen e δ η 4) 0 :=
    hL.smul contDiffAt_const
  have hQF : ContDiffAt ℝ 2 (fun u=>qcoef δ u • scaledGen e δ η 6) 0 :=
    hQ.smul contDiffAt_const
  rw [iteratedDeriv_fun_sub hLF hQF,
    iteratedDeriv_smul_const hL,iteratedDeriv_smul_const hQ]
  simp [lcoef_jet2,qcoef_jet2,neg_smul]

/-- The full seven actual finite-order tangent witnesses. -/
theorem tangentLoop_jet (e δ η : ℝ) (i : GI) :
    iteratedDeriv (jetOrder i)
      (fun u => tangent (fun s => tangentLoop e δ η i s u)) 0 =
      jetFactor i • scaledGen e δ η i := by
  fin_cases i
  · simpa [jetOrder,jetFactor,tangentLoop] using pureX_tangent e δ η
  · simpa [jetOrder,jetFactor,tangentLoop] using pureY_tangent e δ η
  · simpa [jetOrder,jetFactor,tangentLoop] using thirdX_tangent_jet e δ η
  · simpa [jetOrder,jetFactor,tangentLoop] using thirdY_tangent_jet e δ η
  · simpa [jetOrder,jetFactor,tangentLoop] using loopYX_tangent_jet1 e δ η
  · simpa [jetOrder,jetFactor,tangentLoop] using loopYX_tangent_jet2 e δ η
  · simpa [jetOrder,jetFactor,tangentLoop] using loopXY_tangent_jet2 e δ η

theorem jetOrder_le_two (i : GI) : jetOrder i ≤ 2 := by
  fin_cases i <;> decide

theorem jetFactor_abs (i : GI) : 1 ≤ |jetFactor i| := by
  fin_cases i <;> norm_num [jetFactor]

#print axioms pureX_tangent
#print axioms pureY_tangent
#print axioms tangentLoop_zero
#print axioms tcoef_jet2
#print axioms qcoef_jet1
#print axioms qcoef_jet2
#print axioms lcoef_jet1
#print axioms lcoef_jet2
#print axioms thirdX_tangent_jet
#print axioms thirdY_tangent_jet
#print axioms loopYX_tangent_jet1
#print axioms loopYX_tangent_jet2
#print axioms loopXY_tangent_jet2
#print axioms tangentLoop_jet
#print axioms jetOrder_le_two
#print axioms jetFactor_abs

end WignerPaperISteinStreet
end
