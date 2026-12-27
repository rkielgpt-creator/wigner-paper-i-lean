module
public import FixedEulerPolynomialDot
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic
@[expose] public section

namespace WignerPaperIFixedEuler
open Polynomial Real Set MeasureTheory intervalIntegral
open scoped Interval
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

/-! The actual probability density (2/π) u^(1/2)(1−u)^(−1/2).
This proves the integration-by-parts step of fc:finite directly in
the transformed u coordinate, including normalization, integrability
at both endpoints, and the constant-polynomial residual. -/

def rawWeight (u:ℝ):ℝ:=Real.sqrt u*(1-u)^(-(1/2:ℝ))
def weight (u:ℝ):ℝ:=(2/Real.pi)*rawWeight u
def mean (p:P):ℝ:=∫ u in 0..1,weight u*p.eval u

theorem rawWeight_eq (u:ℝ) (_hu:0≤u) (hv:u≤1):
    rawWeight u=Real.sqrt u/Real.sqrt (1-u):=by
  unfold rawWeight
  rw [Real.rpow_neg (sub_nonneg.mpr hv),←Real.sqrt_eq_rpow]
  rfl

theorem weight_nonneg (u:ℝ) (hu:0≤u) (hv:u≤1):0≤weight u:=by
  rw [weight,rawWeight_eq u hu hv]
  positivity

theorem rawWeight_integrable:
    IntervalIntegrable rawWeight volume 0 1:=by
  have h:IntervalIntegrable (fun x:ℝ=>x^(-(1/2:ℝ))) volume 1 0:=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hh:=h.comp_sub_left 1
  have h' :IntervalIntegrable (fun x:ℝ=>(1-x)^(-(1/2:ℝ))) volume 0 1:=by
    simpa using hh
  exact h'.continuousOn_mul Real.continuous_sqrt.continuousOn

theorem weight_integrable:IntervalIntegrable weight volume 0 1:=
  rawWeight_integrable.const_mul _

theorem mean_integrable (p:P):
    IntervalIntegrable (fun u=>weight u*p.eval u) volume 0 1:=
  weight_integrable.mul_continuousOn (Polynomial.continuous p).continuousOn

def primitive (u:ℝ):ℝ:=
  Real.arcsin (Real.sqrt u)-Real.sqrt u*Real.sqrt (1-u)

theorem primitive_hasDerivAt (u:ℝ) (hu:u∈Ioo (0:ℝ) 1):
    HasDerivAt primitive (rawWeight u) u:=by
  have ha:0<Real.sqrt u:=Real.sqrt_pos.2 hu.1
  have hb:0<Real.sqrt (1-u):=Real.sqrt_pos.2 (sub_pos.mpr hu.2)
  have hsa:(Real.sqrt u)^2=u:=Real.sq_sqrt hu.1.le
  have hsb:(Real.sqrt (1-u))^2=1-u:=Real.sq_sqrt (sub_nonneg.mpr hu.2.le)
  have hne1:Real.sqrt u≠1:=by
    intro h
    rw [h] at hsa
    norm_num at hsa
    linarith [hu.2]
  have hs:HasDerivAt (fun x:ℝ=>1-x) (-1) u:=by
    convert (hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u) using 1 <;> first | rfl | norm_num
  have hA:HasDerivAt (fun x:ℝ=>Real.arcsin (Real.sqrt x))
      ((1/Real.sqrt (1-(Real.sqrt u)^2))*(1/(2*Real.sqrt u))) u:=
    (Real.hasDerivAt_arcsin (by linarith) hne1).comp u
      (Real.hasDerivAt_sqrt hu.1.ne')
  have hB:HasDerivAt (fun x:ℝ=>Real.sqrt x*Real.sqrt (1-x))
      ((1/(2*Real.sqrt u))*Real.sqrt (1-u)+
       Real.sqrt u*((1/(2*Real.sqrt (1-u)))*(-1))) u:=
    (Real.hasDerivAt_sqrt hu.1.ne').mul
      ((Real.hasDerivAt_sqrt (sub_pos.mpr hu.2).ne').comp u hs)
  convert hA.sub hB using 1
  · rfl
  · rw [rawWeight_eq u hu.1.le hu.2.le,hsa]
    field_simp [ha.ne',hb.ne']
    nlinarith

theorem weight_integral:(∫ u in (0:ℝ)..1,weight u)=1:=by
  have hc:Continuous primitive:=
    (Real.continuous_arcsin.comp Real.continuous_sqrt).sub
      (Real.continuous_sqrt.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show (0:ℝ)≤1 by norm_num) hc.continuousOn primitive_hasDerivAt rawWeight_integrable
  change (∫ u in (0:ℝ)..1,(2/Real.pi)*rawWeight u)=1
  rw [intervalIntegral.integral_const_mul,h]
  simp [primitive,Real.pi_ne_zero]

theorem mean_C (c:ℝ):mean (C c)=c:=by
  rw [mean]
  simp only [eval_C,intervalIntegral.integral_mul_const,weight_integral,one_mul]

theorem mean_add (p r:P):mean (p+r)=mean p+mean r:=by
  unfold mean
  simp only [eval_add,mul_add]
  rw [intervalIntegral.integral_add (mean_integrable p) (mean_integrable r)]

theorem mean_sub (p r:P):mean (p-r)=mean p-mean r:=by
  unfold mean
  simp only [eval_sub,mul_sub]
  rw [intervalIntegral.integral_sub (mean_integrable p) (mean_integrable r)]

theorem mean_C_mul (c:ℝ) (p:P):mean (C c*p)=c*mean p:=by
  unfold mean
  simp only [eval_mul,eval_C]
  have he:(fun u:ℝ=>weight u*(c*p.eval u))=
      (fun u:ℝ=>c*(weight u*p.eval u)):=by funext u;ring
  rw [he,intervalIntegral.integral_const_mul]

theorem mean_zero:mean (0:P)=0:=by simpa using mean_C 0

theorem mean_sum {ι:Type*} (s:Finset ι) (f:ι→P):
    mean (∑ i∈s,f i)=∑ i∈s,mean (f i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [mean_zero]
  | insert i s hi ih=>rw [Finset.sum_insert hi,mean_add,ih,Finset.sum_insert hi]

def ibpPrimitive (p:P) (u:ℝ):ℝ:=u*Real.sqrt u*Real.sqrt (1-u)*p.eval u

theorem ibpPrimitive_hasDerivAt (p:P) (u:ℝ) (hu:u∈Ioo (0:ℝ) 1):
    HasDerivAt (ibpPrimitive p)
      ((Real.sqrt u/Real.sqrt (1-u))*((3/2-2*u)*p.eval u+u*(1-u)*p.derivative.eval u)) u:=by
  have ha:0<Real.sqrt u:=Real.sqrt_pos.2 hu.1
  have hb:0<Real.sqrt (1-u):=Real.sqrt_pos.2 (sub_pos.mpr hu.2)
  have hsa:(Real.sqrt u)^2=u:=Real.sq_sqrt hu.1.le
  have hsb:(Real.sqrt (1-u))^2=1-u:=Real.sq_sqrt (sub_nonneg.mpr hu.2.le)
  have h1:HasDerivAt (fun x:ℝ=>x*Real.sqrt x)
      (Real.sqrt u+u*(1/(2*Real.sqrt u))) u:=by
    convert (hasDerivAt_id u).mul (Real.hasDerivAt_sqrt hu.1.ne') using 1
    · rfl
    · simp only [id_eq]
      ring
  have hs:HasDerivAt (fun x:ℝ=>1-x) (-1) u:=by
    convert (hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u) using 1 <;> first | rfl | norm_num
  have h2:HasDerivAt (fun x:ℝ=>Real.sqrt (1-x))
      ((1/(2*Real.sqrt (1-u)))*(-1)) u:=
    (Real.hasDerivAt_sqrt (sub_pos.mpr hu.2).ne').comp u hs
  have hhalf:u*(1/(2*Real.sqrt u))=Real.sqrt u/2:=by
    field_simp [ha.ne']; nlinarith
  have hcoef:(Real.sqrt u+u*(1/(2*Real.sqrt u)))*Real.sqrt (1-u)+
      u*Real.sqrt u*((1/(2*Real.sqrt (1-u)))*(-1))=
        (Real.sqrt u/Real.sqrt (1-u))*(3/2-2*u):=by
    rw [hhalf]
    field_simp [hb.ne']
    nlinarith [congrArg (fun x:ℝ=>Real.sqrt u*x) hsb]
  have hcoef':u*Real.sqrt u*Real.sqrt (1-u)=
      (Real.sqrt u/Real.sqrt (1-u))*(u*(1-u)):=by
    field_simp [hb.ne']
    nlinarith [congrArg (fun x:ℝ=>u*Real.sqrt u*x) hsb]
  convert (h1.mul h2).mul (p.hasDerivAt u) using 1
  · rfl
  · simp only [Pi.mul_apply]
    rw [hcoef,hcoef']
    ring

/-- This is the actual integration by parts preserving zero mean.
The factor −1, rather than zero, is essential for general p. -/
theorem mean_qStep (p:P):mean (qStep p)= -mean p:=by
  let r:P:=qStep p+p
  have hc:Continuous (ibpPrimitive p):=
    ((continuous_id.mul Real.continuous_sqrt).mul
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))).mul (Polynomial.continuous p)
  have hd:∀ u∈Ioo (0:ℝ) 1,HasDerivAt (ibpPrimitive p)
      (-(Real.pi/4)*(weight u*r.eval u)) u:=by
    intro u hu
    convert ibpPrimitive_hasDerivAt p u hu using 1
    dsimp [r]
    rw [eval_add,qStep_eval,weight,rawWeight_eq _ hu.1.le hu.2.le]
    field_simp [Real.pi_ne_zero,(Real.sqrt_pos.2 (sub_pos.mpr hu.2)).ne']
    ring
  have hi:IntervalIntegrable (fun u=>-(Real.pi/4)*(weight u*r.eval u)) volume 0 1:=
    (mean_integrable r).const_mul _
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show (0:ℝ)≤1 by norm_num) hc.continuousOn hd hi
  have he:ibpPrimitive p 1-ibpPrimitive p 0=0:=by simp [ibpPrimitive]
  rw [he,intervalIntegral.integral_const_mul] at h
  have hn:-(Real.pi/4)≠0:=by simp [Real.pi_ne_zero]
  have hmean:mean r=0:=mul_eq_zero.mp h |>.resolve_left hn
  change mean (qStep p+p)=0 at hmean
  rw [mean_add] at hmean
  linarith

theorem q_zero_mean:mean (q 0)=0:=by
  have he:q 0=qStep (1:P)+1:=by
    simp [q_rec_zero,qStep,qMiddle]
    have hC2:(C (2:ℝ):P)*C 2=C 4:=by rw [←map_mul];norm_num
    have hC1:(C (4:ℝ):P)=C 3+1:=by rw [←Polynomial.C_1,←map_add];norm_num
    rw [←mul_assoc,hC2,hC1]
    ring
  rw [he,mean_add,mean_qStep]
  ring

theorem q_mean_zero (j:Nat):mean (q j)=0:=by
  induction j with
  | zero=>exact q_zero_mean
  | succ j ih=>rw [q_rec_succ,mean_qStep,ih,neg_zero]

/-- The constant residual in the exact triangular expansion is
the actual beta mean, because all q_j have zero mean and total
mass is one. -/
theorem mean_centered_elimination (l:Nat) (B Q:ℝ) (hB:0≤B) (hQ:0≤Q)
    (p:P) (hd:p.natDegree≤l) (hp:coeffBound p B)
    (hq:∀ j<l,coeffBound (q j) Q) (hz:mean p=0):
    ∃ γ:Nat→ℝ,p=∑ j∈Finset.range l,C (γ j)*q j ∧
      ∀ j<l,|γ j|≤B*(1+Q)^l:=by
  obtain ⟨γ,c,he,hγ⟩:=triangular_elimination l q Q hQ
    (fun j _=>(q_degree_and_top j).1) (fun j _=>(q_degree_and_top j).2)
    hq p B hB hd hp
  have hm:=congrArg mean he
  rw [hz,mean_add,mean_C,mean_sum] at hm
  simp only [mean_C_mul,q_mean_zero,mul_zero,Finset.sum_const_zero,add_zero] at hm
  subst c
  exact ⟨γ,by simpa using he,hγ⟩

#print axioms rawWeight_eq
#print axioms rawWeight_integrable
#print axioms weight_integral
#print axioms mean_C
#print axioms mean_qStep
#print axioms q_mean_zero
#print axioms mean_centered_elimination
end
end WignerPaperIFixedEuler
