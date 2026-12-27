module
public import PhysicalLaguerreEnergy
public import CommutingBulkMass

@[expose] public section
namespace Flandrin
open Set MeasureTheory Real
noncomputable section
theorem physical_wLag_total_square (n:ℕ):(∫t:ℝ in Ioi 0,(wLag n t)^2)=1/2:=by
 have hfun(t:ℝ):(wLag n t)^2=squareLagMass n (2*t):=by
  rw [wLag,lagP_eval,squareLagMass]
  have hs:((-1:ℝ)^n)^2=1:=by rw [sq,←mul_pow];simp
  rw [mul_pow,mul_pow,hs,one_mul,sq (Real.exp (-t)),←Real.exp_add]
  rw [show -t+-t=-(2*t) by ring];ring
 simp_rw [hfun]
 rw [integral_comp_mul_left_Ioi _ _ (by norm_num:0<(2:ℝ))]
 simp [(squareLag_moments n).1] <;> ring
theorem bulk_sonin_upper (n:ℕ)(t:ℝ)(ht:1≤t)(hEt:1≤2*(n:ℝ)+1-t):
 t*soninLag n t ≤ 2*(2*(n:ℝ)+1):=by
 let E:=2*(n:ℝ)+1
 have Epos:0<E:=by dsimp [E];positivity
 have tpos:0≤t:=by linarith
 have wc:Continuous (wLag n):=continuous_iff_continuousAt.mpr fun x=>(wLag_deriv n x).continuousAt
 have dc:Continuous (dwLag n):=continuous_iff_continuousAt.mpr fun x=>(dwLag_deriv n x).continuousAt
 have jc:Continuous (soninLag n):=continuous_iff_continuousAt.mpr fun x=>(soninLag_deriv n x).continuousAt
 let Z:=fun u:ℝ=>u*(dwLag n u)^2+(u-E)*(wLag n u)^2
 have zc:Continuous Z:=by dsimp [Z];fun_prop
 let A:=fun u:ℝ=>(2*E)*(wLag n u)^2
 have ac:Continuous A:=by dsimp [A];fun_prop
 have Jlower:t*soninLag n t≤∫u:ℝ in 0..t,soninLag n u:=by
  have h:=intervalIntegral.integral_mono_on tpos (intervalIntegrable_const (μ:=volume)) (jc.intervalIntegrable 0 t)
   (fun u (hu:u∈Icc 0 t)=>soninLag_antitone n hu.2)
  simpa using h
 have Jupper:(∫u:ℝ in 0..t,soninLag n u)≤(∫u:ℝ in 0..t,Z u)+(∫u:ℝ in 0..t,A u):=by
  rw [←intervalIntegral.integral_add (zc.intervalIntegrable 0 t) (ac.intervalIntegrable 0 t)]
  apply intervalIntegral.integral_mono_on tpos (jc.intervalIntegrable 0 t) ((zc.add ac).intervalIntegrable 0 t)
  intro u hu;change soninLag n u≤Z u+A u;dsimp [soninLag,Z,A,E]
  nlinarith [mul_nonneg hu.1 (sq_nonneg (wLag n u))]
 have integralZ:(∫u:ℝ in 0..t,Z u)=t*wLag n t*dwLag n t:=by
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=t) (fun u _=>lagrangian_boundary n u) (zc.intervalIntegrable 0 t)
 have intsq: (∫u:ℝ in 0..t,(wLag n u)^2)≤1/2:=by
  rw [intervalIntegral.integral_of_le tpos,←physical_wLag_total_square n]
  apply integral_mono_measure (Measure.restrict_mono (show Ioc 0 t⊆Ioi 0 from fun _ hx=>hx.1) le_rfl) (ae_of_all _ fun u=>sq_nonneg (wLag n u))
  exact Integrable.of_integral_ne_zero ((physical_wLag_total_square n).trans_ne (by norm_num))
 have intA:(∫u:ℝ in 0..t,A u)≤E:=by
  dsimp [A];rw [intervalIntegral.integral_const_mul]
  nlinarith [mul_le_mul_of_nonneg_left intsq Epos.le]
 have paid:2*wLag n t*dwLag n t≤soninLag n t:=by
  dsimp [soninLag];nlinarith [sq_nonneg (wLag n t-dwLag n t),mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg (dwLag n t)),mul_nonneg (sub_nonneg.mpr hEt) (sq_nonneg (wLag n t))]
 rw [integralZ] at Jupper
 change t*soninLag n t≤2*E
 nlinarith [mul_le_mul_of_nonneg_left paid tpos]
#print axioms bulk_sonin_upper
end
end Flandrin