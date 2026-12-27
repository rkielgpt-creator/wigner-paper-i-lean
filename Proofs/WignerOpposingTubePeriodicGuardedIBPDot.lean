module
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
@[expose] public section

/-! Periodic angular integration by parts on a support-separated
phase derivative. The reciprocal is a smooth guarded reciprocal
even where the original phase derivative vanishes; no division
by a critical zero and no fictitious boundary cutoff is used.
All iteration is direct Nat.rec and preserves closed support. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set Filter MeasureTheory
open scoped ContDiff Interval Topology

def tubeGuardedReciprocal (d x:ℝ):ℝ :=
  Real.smoothTransition ((x^2-(d/2)^2)/(d^2-(d/2)^2))/x

theorem tubeGuardedReciprocal_zero {d x:ℝ} (hd:0<d) (hx:|x|≤d/2):
    tubeGuardedReciprocal d x=0:=by
  have hh:0<d^2-(d/2)^2:=by nlinarith [sq_pos_of_pos hd]
  have hnum:x^2-(d/2)^2≤0:=by
    have hsq:=pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at hsq
    linarith
  unfold tubeGuardedReciprocal
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hh.le),zero_div]

theorem tubeGuardedReciprocal_mul_exact {d x:ℝ} (hd:0<d) (hx:d≤|x|):
    tubeGuardedReciprocal d x*x=1:=by
  have hh:0<d^2-(d/2)^2:=by nlinarith [sq_pos_of_pos hd]
  have hn:x≠0:=fun h=>by subst x; simp at hx; linarith
  have hsq:=pow_le_pow_left₀ hd.le hx 2
  rw [sq_abs] at hsq
  have harg:1≤(x^2-(d/2)^2)/(d^2-(d/2)^2):=(le_div_iff₀ hh).2 (by linarith)
  unfold tubeGuardedReciprocal
  rw [Real.smoothTransition.one_of_one_le harg,div_mul_cancel₀ _ hn]

theorem tubeGuardedReciprocal_smooth {d:ℝ} (hd:0<d):
    ContDiff ℝ ∞ (tubeGuardedReciprocal d):=by
  have hT:ContDiff ℝ ∞
      (fun x:ℝ=>Real.smoothTransition ((x^2-(d/2)^2)/(d^2-(d/2)^2))):=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx:x=0
  · subst x
    have he:tubeGuardedReciprocal d =ᶠ[𝓝 0] (fun _=>0):=by
      filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show 0<d/2 by positivity)] with y hy
      have hy' : |y|<d/2:=by simpa [Metric.mem_ball,Real.dist_eq] using hy
      exact tubeGuardedReciprocal_zero hd hy'.le
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact hT.contDiffAt.div contDiffAt_id hx

section Joint
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def tubeThetaDerivative (F:E×ℝ→ℂ) (x:E×ℝ):ℂ :=
  fderiv ℝ F x (0,1)

theorem tubeThetaDerivative_smooth {F:E×ℝ→ℂ} (hF:ContDiff ℝ ∞ F):
    ContDiff ℝ ∞ (tubeThetaDerivative F):=by
  exact (ContinuousLinearMap.apply ℝ ℂ ((0,1):E×ℝ)).contDiff.comp
    (hF.fderiv_right (m:=∞) (by simp))

theorem tubeThetaDerivative_eq_deriv {F:E×ℝ→ℂ} (hF:ContDiff ℝ ∞ F)
    (p:E) (θ:ℝ):tubeThetaDerivative F (p,θ)=deriv (fun t=>F (p,t)) θ:=by
  have h:=((hF.differentiable (by simp)).differentiableAt (x:=(p,θ))).hasFDerivAt.comp θ
    (hasFDerivAt_prodMk_right p θ)
  exact h.hasDerivAt.deriv.symm

theorem tubeThetaDerivative_tsupport {F:E×ℝ→ℂ}:
    tsupport (tubeThetaDerivative F)⊆tsupport F:=
  tsupport_fderiv_apply_subset ℝ (0,1)

theorem tubeThetaDerivative_periodic {F:E×ℝ→ℂ} (hF:ContDiff ℝ ∞ F)
    {T:ℝ} (hPer:∀p,Function.Periodic (fun θ=>F (p,θ)) T):
    ∀p,Function.Periodic (fun θ=>tubeThetaDerivative F (p,θ)) T:=by
  intro p θ
  change tubeThetaDerivative F (p,θ+T)=tubeThetaDerivative F (p,θ)
  rw [tubeThetaDerivative_eq_deriv hF,tubeThetaDerivative_eq_deriv hF,←deriv_comp_add_const]
  exact congrArg (fun f:ℝ→ℂ=>deriv f θ) (funext (hPer p))

def tubePeriodicIBPStep (Q:E×ℝ→ℝ) (B:E×ℝ→ℂ) (x:E×ℝ):ℂ :=
  Complex.I*tubeThetaDerivative (fun y=>(Q y:ℂ)*B y) x

def tubePeriodicIBPIter (Q:E×ℝ→ℝ) (B:E×ℝ→ℂ) (n:ℕ):E×ℝ→ℂ :=
  Nat.rec B (fun _ F=>tubePeriodicIBPStep Q F) n

theorem tubePeriodicIBPStep_smooth {Q:E×ℝ→ℝ} {B:E×ℝ→ℂ}
    (hQ:ContDiff ℝ ∞ Q) (hB:ContDiff ℝ ∞ B):
    ContDiff ℝ ∞ (tubePeriodicIBPStep Q B):=
  contDiff_const.mul (tubeThetaDerivative_smooth ((Complex.ofRealCLM.contDiff.comp hQ).mul hB))

theorem tubePeriodicIBPStep_tsupport (Q:E×ℝ→ℝ) (B:E×ℝ→ℂ):
    tsupport (tubePeriodicIBPStep Q B)⊆tsupport B:=by
  have hP:tsupport (fun y=>(Q y:ℂ)*B y)⊆tsupport B:=by
    apply closure_minimal _ isClosed_closure
    intro y hy
    exact subset_tsupport _ (right_ne_zero_of_mul hy)
  have hQ':tsupport (tubeThetaDerivative (fun y=>(Q y:ℂ)*B y))⊆tsupport B:=
    tubeThetaDerivative_tsupport.trans hP
  apply closure_minimal _ isClosed_closure
  intro y hy
  exact hQ' (subset_tsupport _ (right_ne_zero_of_mul hy))

theorem tubePeriodicIBPStep_periodic {Q:E×ℝ→ℝ} {B:E×ℝ→ℂ}
    (hQ:ContDiff ℝ ∞ Q) (hB:ContDiff ℝ ∞ B) {T:ℝ}
    (hQP:∀p,Function.Periodic (fun θ=>Q (p,θ)) T)
    (hBP:∀p,Function.Periodic (fun θ=>B (p,θ)) T):
    ∀p,Function.Periodic (fun θ=>tubePeriodicIBPStep Q B (p,θ)) T:=by
  have hprod:ContDiff ℝ ∞ (fun y:E×ℝ=>(Q y:ℂ)*B y):=(Complex.ofRealCLM.contDiff.comp hQ).mul hB
  have hp:∀p,Function.Periodic (fun θ:ℝ=>(Q (p,θ):ℂ)*B (p,θ)) T:=by
    intro p θ
    change (Q (p,θ+T):ℂ)*B (p,θ+T)=(Q (p,θ):ℂ)*B (p,θ)
    have hq:=hQP p θ
    have hb:=hBP p θ
    change Q (p,θ+T)=Q (p,θ) at hq
    change B (p,θ+T)=B (p,θ) at hb
    rw [hq,hb]
  intro p θ
  change Complex.I*tubeThetaDerivative (fun y=>(Q y:ℂ)*B y) (p,θ+T)=
    Complex.I*tubeThetaDerivative (fun y=>(Q y:ℂ)*B y) (p,θ)
  exact congrArg (fun z:ℂ=>Complex.I*z) (tubeThetaDerivative_periodic hprod hp p θ)

theorem tubePeriodicIBPIter_properties {Q:E×ℝ→ℝ} {B:E×ℝ→ℂ}
    (hQ:ContDiff ℝ ∞ Q) (hB:ContDiff ℝ ∞ B) {T:ℝ}
    (hQP:∀p,Function.Periodic (fun θ=>Q (p,θ)) T)
    (hBP:∀p,Function.Periodic (fun θ=>B (p,θ)) T) (n:ℕ):
    ContDiff ℝ ∞ (tubePeriodicIBPIter Q B n) ∧
      tsupport (tubePeriodicIBPIter Q B n)⊆tsupport B ∧
      ∀p,Function.Periodic (fun θ=>tubePeriodicIBPIter Q B n (p,θ)) T:=by
  induction n with
  | zero=>exact ⟨hB,Subset.rfl,hBP⟩
  | succ n ih=>
    exact ⟨tubePeriodicIBPStep_smooth hQ ih.1,
      (tubePeriodicIBPStep_tsupport Q _).trans ih.2.1,
      tubePeriodicIBPStep_periodic hQ ih.1 hQP ih.2.2⟩

def tubeAngularExp (L:ℝ) (φ:ℝ):ℂ :=
  Complex.exp (Complex.I*(L:ℂ)*(φ:ℂ))

def tubePeriodicAngularIntegral (ψ:E×ℝ→ℝ) (B:E×ℝ→ℂ) (L:ℝ) (p:E):ℂ :=
  ∫θ in 0..2*Real.pi,B (p,θ)*tubeAngularExp L (ψ (p,θ))

/-- Integration by parts with the guarded reciprocal on the true
support. Boundary term cancels by angle periodicity even when the
amplitude does not vanish at either endpoint. -/
theorem tube_periodic_ibp_step
    {ψ D Q:E×ℝ→ℝ} {B:E×ℝ→ℂ} {L:ℝ} (hL:L≠0)
    (hQ:ContDiff ℝ ∞ Q) (hB:ContDiff ℝ ∞ B) (hD:Continuous D)
    (p:E) (hψ:∀θ:ℝ,HasDerivAt (fun t=>ψ (p,t)) (D (p,θ)) θ)
    (hQP:Function.Periodic (fun θ=>Q (p,θ)) (2*Real.pi))
    (hBP:Function.Periodic (fun θ=>B (p,θ)) (2*Real.pi))
    (hWave:Function.Periodic (fun θ=>tubeAngularExp L (ψ (p,θ))) (2*Real.pi))
    (hRecip:∀y∈tsupport B,Q y*D y=1):
    tubePeriodicAngularIntegral ψ B L p=(L:ℂ)⁻¹*
      tubePeriodicAngularIntegral ψ (tubePeriodicIBPStep Q B) L p:=by
  let U:ℝ→ℂ:=fun θ=>(Q (p,θ):ℂ)*B (p,θ)
  let V:ℝ→ℂ:=fun θ=>tubeAngularExp L (ψ (p,θ))
  let U':ℝ→ℂ:=fun θ=>tubeThetaDerivative (fun y=>(Q y:ℂ)*B y) (p,θ)
  let V':ℝ→ℂ:=fun θ=>Complex.I*(L:ℂ)*(D (p,θ):ℂ)*V θ
  have hprod:ContDiff ℝ ∞ (fun y:E×ℝ=>(Q y:ℂ)*B y):=(Complex.ofRealCLM.contDiff.comp hQ).mul hB
  have hU:ContDiff ℝ ∞ U:=hprod.comp (by fun_prop)
  have hUc:Continuous U:=hU.continuous
  have hψc:Continuous (fun θ:ℝ=>ψ (p,θ)):=continuous_iff_continuousAt.mpr
    (fun θ=>(hψ θ).continuousAt)
  have hVc:Continuous V:=by
    unfold V tubeAngularExp
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hψc))
  have hU'c:Continuous U':=(tubeThetaDerivative_smooth hprod).continuous.comp (by fun_prop)
  have hV'c:Continuous V':=by unfold V';fun_prop
  have hUd:∀θ:ℝ,HasDerivAt U (U' θ) θ:=by
    intro θ
    rw [show U' θ=deriv U θ from tubeThetaDerivative_eq_deriv hprod p θ]
    exact (hU.differentiable (by simp)).differentiableAt.hasDerivAt
  have hVd:∀θ:ℝ,HasDerivAt V (V' θ) θ:=by
    intro θ
    have ha:=((hψ θ).ofReal_comp.const_mul (Complex.I*(L:ℂ))).cexp
    convert ha using 1 <;> dsimp [V,V',tubeAngularExp]
    ring
  have hBoundary:U (2*Real.pi)*V (2*Real.pi)-U 0*V 0=0:=by
    have hq:=hQP 0
    have hb:=hBP 0
    have hv:=hWave 0
    simp only [zero_add] at hq hb hv
    simp [U,V,hq,hb,hv]
  have hIB:=intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=0) (b:=2*Real.pi) hUc.continuousOn hVc.continuousOn
    (fun θ _=>hUd θ) (fun θ _=>hVd θ) (hU'c.intervalIntegrable _ _) (hV'c.intervalIntegrable _ _)
  rw [hBoundary,zero_sub] at hIB
  have hPoint(θ:ℝ):U θ*V' θ=(Complex.I*(L:ℂ))*(B (p,θ)*V θ):=by
    by_cases h:B (p,θ)=0
    · simp [U,V',h]
    · have hQD:Q (p,θ)*D (p,θ)=1:=hRecip _ (subset_tsupport _ h)
      have hCast:(Q (p,θ):ℂ)*(D (p,θ):ℂ)=1:=by exact_mod_cast hQD
      unfold U V'
      calc
        _=((Q (p,θ):ℂ)*(D (p,θ):ℂ))*((Complex.I*(L:ℂ))*(B (p,θ)*V θ)):=by ring
        _=_:=by rw [hCast,one_mul]
  have hEq:(∫θ in 0..2*Real.pi,U θ*V' θ)=
      (Complex.I*(L:ℂ))*tubePeriodicAngularIntegral ψ B L p:=by
    simp_rw [hPoint]
    exact intervalIntegral.integral_const_mul _ _
  rw [hEq] at hIB
  have hStep:tubePeriodicAngularIntegral ψ (tubePeriodicIBPStep Q B) L p=
      Complex.I*(∫θ in 0..2*Real.pi,U' θ*V θ):=by
    unfold tubePeriodicAngularIntegral tubePeriodicIBPStep
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul _ _
  let I₀:=tubePeriodicAngularIntegral ψ B L p
  let I₁:=∫θ in 0..2*Real.pi,U' θ*V θ
  have hLC:(L:ℂ)≠0:=by exact_mod_cast hL
  rw [hStep,←div_eq_inv_mul]
  apply (eq_div_iff hLC).2
  change I₀*(L:ℂ)=Complex.I*I₁
  calc
    _=-(Complex.I*Complex.I)*((L:ℂ)*I₀):=by rw [Complex.I_mul_I];ring
    _= -Complex.I*((Complex.I*(L:ℂ))*I₀):=by ring
    _= -Complex.I*(-I₁):=congrArg (fun z:ℂ=>-Complex.I*z) hIB
    _=_:=by ring

theorem tube_periodic_ibp_iter
    {ψ D Q:E×ℝ→ℝ} {B:E×ℝ→ℂ} {L:ℝ} (hL:L≠0)
    (hQ:ContDiff ℝ ∞ Q) (hB:ContDiff ℝ ∞ B) (hD:Continuous D)
    (p:E) (hψ:∀θ:ℝ,HasDerivAt (fun t=>ψ (p,t)) (D (p,θ)) θ)
    (hQP:∀p,Function.Periodic (fun θ=>Q (p,θ)) (2*Real.pi))
    (hBP:∀p,Function.Periodic (fun θ=>B (p,θ)) (2*Real.pi))
    (hWave:Function.Periodic (fun θ=>tubeAngularExp L (ψ (p,θ))) (2*Real.pi))
    (hRecip:∀y∈tsupport B,Q y*D y=1) (N:ℕ):
    tubePeriodicAngularIntegral ψ B L p=((L:ℂ)⁻¹)^N*
      tubePeriodicAngularIntegral ψ (tubePeriodicIBPIter Q B N) L p:=by
  induction N with
  | zero=>simp [tubePeriodicIBPIter]
  | succ N ih=>
    obtain ⟨hS,hSupp,hPer⟩:=tubePeriodicIBPIter_properties hQ hB hQP hBP N
    have hStep:=tube_periodic_ibp_step hL hQ hS hD p hψ (hQP p) (hPer p) hWave
      (fun y hy=>hRecip y (hSupp hy))
    rw [ih,hStep,pow_succ]
    change _=(((L:ℂ)⁻¹)^N*(L:ℂ)⁻¹)*
      tubePeriodicAngularIntegral ψ (tubePeriodicIBPStep Q (tubePeriodicIBPIter Q B N)) L p
    ring

end Joint

#print axioms tubeGuardedReciprocal_zero
#print axioms tubeGuardedReciprocal_mul_exact
#print axioms tubeGuardedReciprocal_smooth
#print axioms tubeThetaDerivative_smooth
#print axioms tubeThetaDerivative_eq_deriv
#print axioms tubeThetaDerivative_tsupport
#print axioms tubeThetaDerivative_periodic
#print axioms tubePeriodicIBPStep_smooth
#print axioms tubePeriodicIBPStep_tsupport
#print axioms tubePeriodicIBPStep_periodic
#print axioms tubePeriodicIBPIter_properties
#print axioms tube_periodic_ibp_step
#print axioms tube_periodic_ibp_iter
end Wigner.Opposing.Tube
