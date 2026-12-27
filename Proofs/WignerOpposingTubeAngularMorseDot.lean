module
public import WignerOpposingTubeAngularPhaseGeometryDot
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! Exact normalized quadratic chart near either angular critical
point, with explicit sign, uniform curvature and derivative
bounds. The positive derivative supplies the actual monotone
change of variables used in stationary phase. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Real Set MeasureTheory intervalIntegral
open scoped ContDiff Interval Topology

def tubeAngularSign0 (A:ℝ):ℝ:=if 0<A then -1 else 1
def tubeAngularSignPi (A:ℝ):ℝ:= -tubeAngularSign0 A

theorem tubeAngularSign0_cases (A:ℝ):tubeAngularSign0 A=1∨tubeAngularSign0 A= -1 := by
  unfold tubeAngularSign0
  split_ifs <;> simp

theorem tubeAngularSignPi_cases (A:ℝ):tubeAngularSignPi A=1∨tubeAngularSignPi A= -1 := by
  rcases tubeAngularSign0_cases A with h|h <;> simp [tubeAngularSignPi,h]

theorem tubeAngularSign0_curvature {A r:ℝ} (hr:|r/A|≤1/4) :
    3*|A|/4≤tubeAngularSign0 A*tubeAngularPhaseDD A (tubeAngularCritical0 A r) := by
  have hc:=tubeAngularCritical0_curvature hr
  unfold tubeAngularSign0 tubeAngularPhaseDD
  split_ifs with hA
  · rw [abs_of_pos hA]
    nlinarith [mul_le_mul_of_nonneg_left hc hA.le]
  · have ha:A≤0:=le_of_not_gt hA
    rw [abs_of_nonpos ha]
    nlinarith [mul_le_mul_of_nonneg_left hc (neg_nonneg.mpr ha)]

theorem tubeAngularSignPi_curvature {A r:ℝ} (hr:|r/A|≤1/4) :
    3*|A|/4≤tubeAngularSignPi A*tubeAngularPhaseDD A (tubeAngularCriticalPi A r) := by
  have h:=tubeAngularSign0_curvature hr
  unfold tubeAngularSignPi tubeAngularPhaseDD tubeAngularCriticalPi
  rw [cos_pi_sub]
  unfold tubeAngularPhaseDD at h
  nlinarith

theorem tubeAngularCurvature_signed_band {A c u σ:ℝ}
    (hσ:σ=1∨σ= -1) (hc:3*|A|/4≤σ*tubeAngularPhaseDD A c)
    (hu:|u|≤1/4) {t:ℝ} (ht:t∈Icc 0 1) :
    |A|/2≤σ*tubeAngularPhaseDD A (c+t*u) ∧
      σ*tubeAngularPhaseDD A (c+t*u)≤|A| := by
  have hσabs:|σ|=1:=by rcases hσ with h|h <;> simp [h]
  have hcos:=abs_cos_sub_cos_le (c+t*u) c
  rw [show c+t*u-c=t*u by ring,abs_mul,abs_of_nonneg ht.1] at hcos
  have hdiff : |σ*tubeAngularPhaseDD A (c+t*u)-σ*tubeAngularPhaseDD A c|≤|A|/4 := by
    unfold tubeAngularPhaseDD
    rw [show σ*(-A*cos (c+t*u))-σ*(-A*cos c)=
      σ*(-A)*(cos (c+t*u)-cos c) by ring,abs_mul,abs_mul,hσabs,one_mul,abs_neg]
    calc
      _≤|A| * (t*|u|):=mul_le_mul_of_nonneg_left hcos (abs_nonneg A)
      _≤|A| * (1/4):=mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (abs_nonneg u) ht.2).trans hu) (abs_nonneg A)
      _=_:=by ring
  constructor
  · linarith [(abs_le.mp hdiff).1]
  · calc
      _≤|σ*tubeAngularPhaseDD A (c+t*u)|:=le_abs_self _
      _=|A| * |cos (c+t*u)|:=by simp [tubeAngularPhaseDD,abs_mul,hσabs]
      _≤|A|:=mul_le_of_le_one_right (abs_nonneg A) (abs_cos_le_one _)

theorem tubeAngularQuadraticWeight_signed_bounds {A c u σ:ℝ}
    (hσ:σ=1∨σ= -1) (hc:3*|A|/4≤σ*tubeAngularPhaseDD A c) (hu:|u|≤1/4) :
    |A|/2≤σ*tubeAngularQuadraticWeight A c u ∧
      σ*tubeAngularQuadraticWeight A c u≤|A| := by
  let f:=fun t:ℝ=>(1-t)*σ*tubeAngularPhaseDD A (c+t*u)
  have hfi:IntervalIntegrable f volume 0 1:=
    Continuous.intervalIntegrable (by unfold f tubeAngularPhaseDD;fun_prop) _ _
  have hLo:IntervalIntegrable (fun t:ℝ=>(1-t)*(|A|/2)) volume 0 1:=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hHi:IntervalIntegrable (fun t:ℝ=>(1-t)*|A|) volume 0 1:=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h1:=intervalIntegral.integral_mono_on (by norm_num:(0:ℝ)≤1) hLo hfi
    (fun t ht=>by
      unfold f
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (tubeAngularCurvature_signed_band hσ hc hu ht).1
        (sub_nonneg.mpr ht.2))
  have h2:=intervalIntegral.integral_mono_on (by norm_num:(0:ℝ)≤1) hfi hHi
    (fun t ht=>by
      unfold f
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (tubeAngularCurvature_signed_band hσ hc hu ht).2
        (sub_nonneg.mpr ht.2))
  have hInt:(∫ t:ℝ in 0..1,(1-t))=1/2 := by
    change (∫ t:ℝ in 0..1,(fun _ : ℝ=>(1:ℝ)) t - id t)=1/2
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (continuous_id.intervalIntegrable _ _),intervalIntegral.integral_const]
    simp only [id_eq]
    rw [integral_id]
    norm_num
  rw [intervalIntegral.integral_mul_const,hInt] at h1 h2
  have hEq:σ*tubeAngularQuadraticWeight A c u=2*(∫ t in 0..1,f t) := by
    have he:f=(fun t:ℝ=>σ*((1-t)*tubeAngularPhaseDD A (c+t*u))) := by
      funext t
      unfold f
      ring
    rw [he,intervalIntegral.integral_const_mul]
    unfold tubeAngularQuadraticWeight
    ring
  rw [hEq]
  constructor <;> linarith

theorem tubeAngularPhaseD_signed_average {A c u σ:ℝ}
    (hσ:σ=1∨σ= -1) (hc:3*|A|/4≤σ*tubeAngularPhaseDD A c) (hu:|u|≤1/4) :
    |A|/2≤σ*(∫ t in 0..1,tubeAngularPhaseDD A (c+t*u)) := by
  have hi:IntervalIntegrable (fun t:ℝ=>σ*tubeAngularPhaseDD A (c+t*u)) volume 0 1 :=
    Continuous.intervalIntegrable (by unfold tubeAngularPhaseDD;fun_prop) _ _
  have h:=intervalIntegral.integral_mono_on (by norm_num:(0:ℝ)≤1)
    (intervalIntegrable_const (μ:=volume)) hi
    (fun t ht => (tubeAngularCurvature_signed_band hσ hc hu ht).1)
  rw [intervalIntegral.integral_const,intervalIntegral.integral_const_mul] at h
  simpa [smul_eq_mul] using h

def tubeAngularMorse (A c σ u:ℝ):ℝ:=
  u*Real.sqrt (σ*tubeAngularQuadraticWeight A c u)

theorem tubeAngularSignedWeight_smooth (A c σ:ℝ) :
    ContDiff ℝ ∞ (fun v:ℝ=>σ*tubeAngularQuadraticWeight A c v) := by
  let ι:ℝ→(ℝ×ℝ)×ℝ := fun v=>((A,c),v)
  have hi:ContDiff ℝ ∞ ι := by unfold ι; fun_prop
  have hj:ContDiff ℝ ∞ ((fun p:(ℝ×ℝ)×ℝ=>tubeAngularQuadraticWeight p.1.1 p.1.2 p.2)∘ι) :=
    tubeAngularQuadraticWeight_smooth.comp hi
  have hk:ContDiff ℝ ∞ (σ • ((fun p:(ℝ×ℝ)×ℝ=>tubeAngularQuadraticWeight p.1.1 p.1.2 p.2)∘ι)) :=
    ContDiff.const_smul σ hj
  exact hk

set_option maxHeartbeats 600000 in
theorem tubeAngularMorse_smoothAt {A c σ u:ℝ}
    (hA:A≠0) (hσ:σ=1∨σ= -1)
    (hc:3*|A|/4≤σ*tubeAngularPhaseDD A c) (hu:|u|≤1/4) :
    ContDiffAt ℝ ∞ (tubeAngularMorse A c σ) u := by
  have hQ:=tubeAngularSignedWeight_smooth A c σ
  have hp:0<σ*tubeAngularQuadraticWeight A c u :=
    (div_pos (abs_pos.mpr hA) (by norm_num : (0:ℝ)<2)).trans_le (tubeAngularQuadraticWeight_signed_bounds hσ hc hu).1
  unfold tubeAngularMorse
  exact contDiffAt_id.mul (hQ.contDiffAt.sqrt hp.ne')

theorem tubeAngularMorse_exact {A r c σ u:ℝ}
    (hA:A≠0) (hσ:σ=1∨σ= -1) (hstationary:tubeAngularPhaseD A r c=0)
    (hc:3*|A|/4≤σ*tubeAngularPhaseDD A c) (hu:|u|≤1/4) :
    tubeAngularPhase A r (c+u)-tubeAngularPhase A r c=
      σ*(tubeAngularMorse A c σ u)^2/2 := by
  have h:=tubeAngularPhase_quadratic_identity A r c u
  rw [hstationary,mul_zero,sub_zero] at h
  have hQ:=tubeAngularQuadraticWeight_signed_bounds hσ hc hu
  have hs:σ^2=1:=by rcases hσ with e|e <;> simp [e]
  unfold tubeAngularMorse
  rw [h,mul_pow,Real.sq_sqrt ((div_nonneg (abs_nonneg A) (by norm_num : (0:ℝ)≤2)).trans hQ.1)]
  calc
    _=σ^2*(u^2*tubeAngularQuadraticWeight A c u/2) := by rw [hs,one_mul]
    _=_ := by ring

/-- Uniform positive chart Jacobian on the fixed small neighborhood.
It is proved from the actual phase identities, not assumed as a
property of a coordinate change. -/
theorem tubeAngularMorse_deriv_lower {A r c σ u:ℝ}
    (hA:A≠0) (hσ:σ=1∨σ= -1) (hstationary:tubeAngularPhaseD A r c=0)
    (hc:3*|A|/4≤σ*tubeAngularPhaseDD A c) (hu:|u|<1/4) :
    Real.sqrt |A|/2≤deriv (tubeAngularMorse A c σ) u := by
  let v:=tubeAngularMorse A c σ
  let Q:=fun w=>σ*tubeAngularQuadraticWeight A c w
  have hQb:=tubeAngularQuadraticWeight_signed_bounds hσ hc hu.le
  have hp:0<Q u:=(div_pos (abs_pos.mpr hA) (by norm_num : (0:ℝ)<2)).trans_le hQb.1
  have hsqrt:0<Real.sqrt (Q u):=Real.sqrt_pos.2 hp
  have hv:=tubeAngularMorse_smoothAt hA hσ hc hu.le
  have hD:HasDerivAt v (deriv v u) u:=hv.differentiableAt (by simp) |>.hasDerivAt
  have hApos:0 < Real.sqrt |A|:=Real.sqrt_pos.2 (abs_pos.mpr hA)
  have hs:σ^2=1:=by rcases hσ with e|e <;> simp [e]
  by_cases hz:u=0
  · subst u
    have hq:ContDiffAt ℝ ∞ Q 0 := (tubeAngularSignedWeight_smooth A c σ).contDiffAt
    have hd:HasDerivAt (fun w=>Real.sqrt (Q w)) (deriv (fun w=>Real.sqrt (Q w)) 0) 0 :=
      (hq.sqrt hp.ne').differentiableAt (by simp) |>.hasDerivAt
    have hh:HasDerivAt v (Real.sqrt (Q 0)) 0 := by
      convert (hasDerivAt_id (0:ℝ)).mul hd using 1
      · rfl
      · simp
    have he:=hD.unique hh
    rw [he]
    apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [div_pow,Real.sq_sqrt (abs_nonneg _),Real.sq_sqrt hp.le]
    linarith [hQb.1,abs_nonneg A]
  · have hU:u∈Ioo (-(1/4:ℝ)) (1/4:ℝ):=abs_lt.mp hu
    have he:(fun w=>tubeAngularPhase A r (c+w)-tubeAngularPhase A r c)
        =ᶠ[𝓝 u] (fun w=>σ*(v w)^2/2) := by
      filter_upwards [isOpen_Ioo.mem_nhds hU] with w hw
      exact tubeAngularMorse_exact hA hσ hstationary hc (abs_lt.mpr hw).le
    have hP:HasDerivAt (fun w=>tubeAngularPhase A r (c+w)-tubeAngularPhase A r c)
        (tubeAngularPhaseD A r (c+u)) u := by
      have hh:=(tubeAngularPhase_hasDeriv A r (c+u)).comp u
        ((hasDerivAt_id u).const_add c)
      convert hh.sub_const (tubeAngularPhase A r c) using 1
      · funext w; simp only [Function.comp_apply] <;> ring
      · ring
    have hV:HasDerivAt (fun w=>σ*(v w)^2/2) (σ*v u*deriv v u) u := by
      convert ((hD.pow 2).const_mul σ).div_const 2 using 1 <;> ring
    have hder:=hP.unique (hV.congr_of_eventuallyEq he)
    have hav:=tubeAngularPhaseD_average_identity A r c u
    rw [hstationary,sub_zero] at hav
    let J:=∫ t in 0..1,tubeAngularPhaseDD A (c+t*u)
    have hJ:|A|/2≤σ*J:=tubeAngularPhaseD_signed_average hσ hc hu.le
    change tubeAngularPhaseD A r (c+u)=u*J at hav
    rw [hav] at hder
    have heq:σ*J=Real.sqrt (Q u)*deriv v u := by
      apply mul_left_cancel₀ hz
      calc
        u*(σ*J)=σ*(u*J):=by ring
        _=σ*(σ*v u*deriv v u):=by rw [hder]
        _=u*(Real.sqrt (Q u)*deriv v u):=by
          change σ*(σ*(u*Real.sqrt (Q u))*deriv v u)=_
          calc
            _=σ^2*(u*(Real.sqrt (Q u)*deriv v u)):=by ring
            _=_:=by rw [hs,one_mul]
    have hDpos:0<deriv v u:=by
      have h:=hJ
      rw [heq] at h
      by_contra! hn
      have :=mul_nonpos_of_nonneg_of_nonpos hsqrt.le hn
      linarith [abs_pos.mpr hA]
    have hW:Real.sqrt (Q u)≤Real.sqrt |A|:=Real.sqrt_le_sqrt hQb.2
    have hh:|A|/2≤Real.sqrt |A| * deriv v u:=by
      rw [heq] at hJ
      exact hJ.trans (mul_le_mul_of_nonneg_right hW hDpos.le)
    apply (le_of_mul_le_mul_left _ hApos)
    rw [show Real.sqrt |A| * (Real.sqrt |A|/2)=|A|/2 by
      nlinarith only [Real.sq_sqrt (abs_nonneg A)] ]
    exact hh

theorem tubeAngularMorse_strictMono {A r c σ:ℝ}
    (hA:A≠0) (hσ:σ=1∨σ= -1) (hstationary:tubeAngularPhaseD A r c=0)
    (hc:3*|A|/4≤σ*tubeAngularPhaseDD A c) :
    StrictMonoOn (tubeAngularMorse A c σ) (Ioo (-(1/4:ℝ)) (1/4)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro u hu
    exact (tubeAngularMorse_smoothAt hA hσ hc (abs_lt.mpr hu).le).continuousAt.continuousWithinAt
  · intro u hu
    have h:|u|<1/4:=abs_lt.mpr (by simpa only [isOpen_Ioo.interior_eq,Set.mem_Ioo] using hu)
    exact (div_pos (Real.sqrt_pos.2 (abs_pos.mpr hA)) (by norm_num : (0:ℝ)<2)).trans_le
      (tubeAngularMorse_deriv_lower hA hσ hstationary hc h)

#print axioms tubeAngularSign0_curvature
#print axioms tubeAngularSignPi_curvature
#print axioms tubeAngularQuadraticWeight_signed_bounds
#print axioms tubeAngularMorse_exact
#print axioms tubeAngularMorse_deriv_lower
#print axioms tubeAngularMorse_strictMono
end Wigner.Opposing.Tube
