module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.LinearCombination
@[expose] public section

/-! Literal angular stationary/nonstationary geometry of §6.5.
The scalar A is g sqrt(UW), r=n/κ, with no missing phase derivative.
The critical coordinate is obtained from the actual integral
second-order Taylor identity rather than a postulated Morse chart. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Real MeasureTheory Set intervalIntegral
open scoped ContDiff Interval Topology

def tubeAngularPhase (A r θ:ℝ):ℝ:=A*cos θ-r*θ
def tubeAngularPhaseD (A r θ:ℝ):ℝ:= -A*sin θ-r
def tubeAngularPhaseDD (A θ:ℝ):ℝ:= -A*cos θ

theorem tubeAngularPhase_hasDeriv (A r θ:ℝ) :
    HasDerivAt (tubeAngularPhase A r) (tubeAngularPhaseD A r θ) θ := by
  unfold tubeAngularPhase tubeAngularPhaseD
  convert ((hasDerivAt_cos θ).const_mul A).sub
    ((hasDerivAt_id θ).const_mul r) using 1 <;> first | rfl | ring

theorem tubeAngularPhaseD_hasDeriv (A r θ:ℝ) :
    HasDerivAt (tubeAngularPhaseD A r) (tubeAngularPhaseDD A θ) θ := by
  unfold tubeAngularPhaseD tubeAngularPhaseDD
  convert ((hasDerivAt_sin θ).const_mul (-A)).sub_const r using 1

def tubeAngularCritical0 (A r:ℝ):ℝ:=arcsin (-r/A)
def tubeAngularCriticalPi (A r:ℝ):ℝ:=π-tubeAngularCritical0 A r

theorem tubeAngularCritical0_stationary {A r:ℝ} (hA:A≠0) (hr:|r/A|≤1/4) :
    tubeAngularPhaseD A r (tubeAngularCritical0 A r)=0 := by
  have h:|-r/A|≤1/4 := by simpa [abs_div] using hr
  unfold tubeAngularPhaseD tubeAngularCritical0
  rw [sin_arcsin (by linarith [(abs_le.mp h).1]) (by linarith [(abs_le.mp h).2])]
  field_simp [hA]
  ring

theorem tubeAngularCriticalPi_stationary {A r:ℝ} (hA:A≠0) (hr:|r/A|≤1/4) :
    tubeAngularPhaseD A r (tubeAngularCriticalPi A r)=0 := by
  unfold tubeAngularCriticalPi tubeAngularPhaseD
  rw [sin_pi_sub]
  exact tubeAngularCritical0_stationary hA hr

theorem tubeAngularCritical0_curvature {A r:ℝ} (hr:|r/A|≤1/4) :
    3/4≤cos (tubeAngularCritical0 A r) := by
  have hs: (-r/A)^2≤(1/4:ℝ)^2 := by
    have h: |r/A|^2≤(1/4:ℝ)^2 := pow_le_pow_left₀ (abs_nonneg _) hr _
    rw [sq_abs] at h
    simpa [neg_div] using h
  have hsafe:0≤1-(-r/A)^2:=by nlinarith
  unfold tubeAngularCritical0
  rw [cos_arcsin]
  apply (sq_le_sq₀ (by norm_num) (sqrt_nonneg _)).mp
  rw [sq_sqrt hsafe]
  nlinarith

theorem tubeAngularCriticalPi_curvature {A r:ℝ} (hr:|r/A|≤1/4) :
    cos (tubeAngularCriticalPi A r)≤ -(3/4:ℝ) := by
  unfold tubeAngularCriticalPi
  rw [cos_pi_sub]
  linarith [tubeAngularCritical0_curvature hr]

theorem tubeAngularCritical0_smoothAt {A r:ℝ} (hA:A≠0) (hr:|r/A|<1) :
    ContDiffAt ℝ ∞ (fun p:ℝ×ℝ=>tubeAngularCritical0 p.1 p.2) (A,r) := by
  unfold tubeAngularCritical0
  have h:|-r/A|<1:=by simpa [abs_div] using hr
  apply (Real.contDiffAt_arcsin (by intro e; rw [e] at h; norm_num at h)
    (by intro e; rw [e] at h; norm_num at h)).comp _ _
  exact ((contDiffAt_snd.neg).div contDiffAt_fst hA)

theorem tubeAngularCriticalPi_smoothAt {A r:ℝ} (hA:A≠0) (hr:|r/A|<1) :
    ContDiffAt ℝ ∞ (fun p:ℝ×ℝ=>tubeAngularCriticalPi p.1 p.2) (A,r) := by
  unfold tubeAngularCriticalPi
  exact contDiffAt_const.sub (tubeAngularCritical0_smoothAt hA hr)

/-- Away from the two fixed angular neighborhoods the normalized
phase derivative is bounded below by |A|/4 in the small-index band. -/
theorem tubeAngularPhase_nonstationary_complement {A r θ:ℝ}
    (hr:|r|≤|A|/4) (hs:1/2≤|sin θ|) :
    |A|/4≤|tubeAngularPhaseD A r θ| := by
  have h:=abs_add_le (A*sin θ+r) (-r)
  rw [show A*sin θ+r+ -r=A*sin θ by ring,abs_neg,abs_mul] at h
  have hh:=mul_le_mul_of_nonneg_left hs (abs_nonneg A)
  unfold tubeAngularPhaseD
  rw [show -A*sin θ-r= -(A*sin θ+r) by ring,abs_neg]
  linarith

/-- In the large-index band normalize by the actual n, not by
κ, so no unbounded n/κ derivative is silently assumed. -/
theorem tubeAngularPhase_large_index {A r θ:ℝ} (hr:0<r) (h:2*|A|≤r) :
    r/2≤|tubeAngularPhaseD A r θ| := by
  have hh:=abs_add_le (A*sin θ+r) (-(A*sin θ))
  rw [show A*sin θ+r+ -(A*sin θ)=r by ring,abs_of_pos hr,abs_neg,abs_mul] at hh
  have hm:=mul_le_of_le_one_right (abs_nonneg A) (abs_sin_le_one θ)
  unfold tubeAngularPhaseD
  rw [show -A*sin θ-r= -(A*sin θ+r) by ring,abs_neg]
  linarith

def tubeAngularQuadraticWeight (A c u:ℝ):ℝ:=
  2*(∫ t in 0..1,(1-t)*tubeAngularPhaseDD A (c+t*u))

theorem tubeAngularQuadraticWeight_smooth :
    ContDiff ℝ ∞ (fun p:(ℝ×ℝ)×ℝ=>tubeAngularQuadraticWeight p.1.1 p.1.2 p.2) := by
  let f : ((ℝ×ℝ)×ℝ)→ℝ→ℝ :=
    fun p t=>(1-t)*tubeAngularPhaseDD p.1.1 (p.1.2+t*p.2)
  have hf:ContDiff ℝ ∞ f.uncurry := by
    unfold f tubeAngularPhaseDD Function.uncurry
    fun_prop
  have hi:=ContDiff.parametric_integral (μ:=(volume:Measure ℝ))
    (k:=Icc 0 1) (s₀:=Ioc 0 1) isCompact_Icc Ioc_subset_Icc_self
    (by rw [Real.volume_Ioc];simp) hf
  unfold tubeAngularQuadraticWeight
  simp_rw [intervalIntegral.integral_of_le (by norm_num: (0:ℝ)≤1)]
  exact contDiff_const.mul hi

/-- Actual Taylor identity, including u=0. Integrate the
derivative of (1-t)u ψ'(c+tu)+ψ(c+tu). -/
theorem tubeAngularPhase_quadratic_identity (A r c u:ℝ) :
    tubeAngularPhase A r (c+u)-tubeAngularPhase A r c-u*tubeAngularPhaseD A r c =
      u^2*tubeAngularQuadraticWeight A c u/2 := by
  let F:=fun t:ℝ=>(1-t)*u*tubeAngularPhaseD A r (c+t*u)+tubeAngularPhase A r (c+t*u)
  have hd (t:ℝ):HasDerivAt F (u^2*((1-t)*tubeAngularPhaseDD A (c+t*u))) t := by
    have hInner:HasDerivAt (fun t=>c+t*u) u t := by
      simpa using ((hasDerivAt_id t).mul_const u).const_add c
    have h1:=((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).mul_const u
    have h2:=(tubeAngularPhaseD_hasDeriv A r (c+t*u)).comp t hInner
    have h3:=(tubeAngularPhase_hasDeriv A r (c+t*u)).comp t hInner
    convert (h1.mul h2).add h3 using 1
    · rfl
    · simp only [Function.comp_apply,Pi.sub_apply,id_eq]
      ring
  have hi:IntervalIntegrable (fun t:ℝ=>u^2*((1-t)*tubeAngularPhaseDD A (c+t*u))) volume 0 1 :=
    Continuous.intervalIntegrable (by unfold tubeAngularPhaseDD;fun_prop) _ _
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hd t) hi
  rw [intervalIntegral.integral_const_mul] at h
  unfold F at h
  simp only [sub_self,zero_mul,zero_add,one_mul,sub_zero,add_zero] at h
  unfold tubeAngularQuadraticWeight
  calc
    _=u^2*(∫ t in 0..1,(1-t)*tubeAngularPhaseDD A (c+t*u)) := by linarith only [h]
    _=_ := by ring

theorem tubeAngularPhaseD_average_identity (A r c u:ℝ) :
    tubeAngularPhaseD A r (c+u)-tubeAngularPhaseD A r c =
      u*(∫ t in 0..1,tubeAngularPhaseDD A (c+t*u)) := by
  have hd (t:ℝ):HasDerivAt (fun t=>tubeAngularPhaseD A r (c+t*u))
      (u*tubeAngularPhaseDD A (c+t*u)) t := by
    have hi:HasDerivAt (fun t=>c+t*u) u t := by
      simpa using ((hasDerivAt_id t).mul_const u).const_add c
    convert (tubeAngularPhaseD_hasDeriv A r (c+t*u)).comp t hi using 1 <;> first | rfl | ring
  have hh:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hd t)
    (Continuous.intervalIntegrable (by unfold tubeAngularPhaseDD;fun_prop) 0 1)
  rw [intervalIntegral.integral_const_mul] at hh
  simpa using hh.symm

#print axioms tubeAngularCritical0_stationary
#print axioms tubeAngularCritical0_curvature
#print axioms tubeAngularPhase_nonstationary_complement
#print axioms tubeAngularPhase_large_index
#print axioms tubeAngularQuadraticWeight_smooth
#print axioms tubeAngularPhase_quadratic_identity
#print axioms tubeAngularPhaseD_average_identity
end Wigner.Opposing.Tube
