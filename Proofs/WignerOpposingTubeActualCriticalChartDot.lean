module
public import WignerOpposingTubeMorseDressedPullbackDot
public import WignerOpposingTubeHighJointChartDot
public import WignerOpposingTubeAngularPhaseGeometryDot
public import WignerOpposingTubeAngularMorseDot
public import WignerOpposingTubeAngularJointInverseDot
@[expose] public section

/-! The two actual signed critical angular charts of §6.5. Fixed
scale coordinates and ν=n/μ are included in the joint parameter;
z,U,V remain free. The original θ is critical point plus offset u.
Both signs of g are handled, with a constant signature on each signed
annulus. No inverse-chart existence or Jacobian sign is assumed. -/
noncomputable section
set_option maxHeartbeats 320000
namespace Wigner.Opposing.Tube
open Set Filter Real
open scoped ContDiff Topology

abbrev TubeCriticalParam:=(Fin 6→ℝ)×(ℝ×(ℝ×(ℝ×ℝ)))

def tubeCriticalRawPoint (p:TubeCriticalParam) (θ:ℝ):TubeHighJointCoord:=
  Fin.append p.1 ![p.2.2.1,p.2.2.2.1,p.2.2.2.2,θ]

def tubeCriticalAmpParam (p:TubeCriticalParam):ℝ:=
  p.1 5*Real.sqrt p.2.2.2.1*Real.sqrt p.2.2.2.2

def tubeCriticalBranch (flip:Bool) (p:TubeCriticalParam):ℝ :=
  if flip then tubeAngularCriticalPi (tubeCriticalAmpParam p) p.2.1
  else tubeAngularCritical0 (tubeCriticalAmpParam p) p.2.1

def tubeCriticalSign (positive flip:Bool):ℝ:=
  if positive then (if flip then 1 else -1) else (if flip then -1 else 1)

def tubeCriticalDomain (e:ℝ) (positive:Bool):Set TubeCriticalParam:=
  {p|tubeCriticalRawPoint p 0∈tubeHighChartOpen e ∧
    (if positive then 0<p.1 5 else p.1 5<0) ∧
    |p.2.1/tubeCriticalAmpParam p|<1/4}

def tubeCriticalMorseCoord (positive flip:Bool) (p:TubeCriticalParam×ℝ):ℝ :=
  tubeAngularMorse (tubeCriticalAmpParam p.1) (tubeCriticalBranch flip p.1)
    (tubeCriticalSign positive flip) p.2

def tubeCriticalPhysicalPoint (flip:Bool) (p:TubeCriticalParam×ℝ):TubeHighJointCoord :=
  tubeCriticalRawPoint p.1 (tubeCriticalBranch flip p.1+p.2)

theorem tubeCriticalRawPoint_coordinates (p:TubeCriticalParam) (θ:ℝ):
    tubeCriticalRawPoint p θ=
      ![p.1 0,p.1 1,p.1 2,p.1 3,p.1 4,p.1 5,
        p.2.2.1,p.2.2.2.1,p.2.2.2.2,θ]:=by
  funext i
  fin_cases i <;> rfl

theorem tubeCriticalRawPoint_smooth:
    ContDiff ℝ ∞ (fun p:TubeCriticalParam×ℝ=>tubeCriticalRawPoint p.1 p.2):=by
  apply contDiff_pi.2
  intro i
  simp_rw [tubeCriticalRawPoint_coordinates]
  fin_cases i
  · change ContDiff ℝ ∞ (fun x : TubeCriticalParam × ℝ => x.1.1 0)
    fun_prop
  · change ContDiff ℝ ∞ (fun x : TubeCriticalParam × ℝ => x.1.1 1)
    fun_prop
  · change ContDiff ℝ ∞ (fun x : TubeCriticalParam × ℝ => x.1.1 2)
    fun_prop
  · change ContDiff ℝ ∞ (fun x : TubeCriticalParam × ℝ => x.1.1 3)
    fun_prop
  · change ContDiff ℝ ∞ (fun x : TubeCriticalParam × ℝ => x.1.1 4)
    fun_prop
  · change ContDiff ℝ ∞ (fun x : TubeCriticalParam × ℝ => x.1.1 5)
    fun_prop
  · change ContDiff ℝ ∞ (fun x : TubeCriticalParam × ℝ => x.1.2.2.1)
    fun_prop
  · change ContDiff ℝ ∞ (fun x : TubeCriticalParam × ℝ => x.1.2.2.2.1)
    fun_prop
  · change ContDiff ℝ ∞ (fun x : TubeCriticalParam × ℝ => x.1.2.2.2.2)
    fun_prop
  · change ContDiff ℝ ∞ (fun x : TubeCriticalParam × ℝ => x.2)
    fun_prop

theorem tubeCriticalRawPoint_safe {e:ℝ} {p:TubeCriticalParam}
    (hp:tubeCriticalRawPoint p 0∈tubeHighChartOpen e) (θ:ℝ):
    tubeCriticalRawPoint p θ∈tubeHighChartOpen e:=by
  change tubeHighChartP (tubeCriticalRawPoint p θ)∈tubeHighScalarDomain e ∧
    tubeHighChartP (tubeCriticalRawPoint p θ)∈highResidualDomain (shearB e) ∧
    tubeHighChartZ (tubeCriticalRawPoint p θ)∈tubeMixedDomain ∧
    0<tubeCriticalRawPoint p θ 7 ∧0<tubeCriticalRawPoint p θ 8
  simpa [tubeHighChartOpen,tubeCriticalRawPoint_coordinates,tubeHighChartP,tubeHighChartZ] using hp

theorem tubeCritical_positive_energy {e:ℝ} {positive:Bool} {p:TubeCriticalParam}
    (hp:p∈tubeCriticalDomain e positive):
    0<p.2.2.2.1 ∧ 0<p.2.2.2.2:=by
  have h:=hp.1.2.2.2
  simpa [tubeCriticalRawPoint_coordinates] using h

theorem tubeCriticalAmpParam_continuous:Continuous tubeCriticalAmpParam:=by
  unfold tubeCriticalAmpParam
  fun_prop

theorem tubeCriticalAmpParam_smoothAt {e:ℝ} {positive:Bool} {p:TubeCriticalParam}
    (hp:p∈tubeCriticalDomain e positive):
    ContDiffAt ℝ ∞ tubeCriticalAmpParam p:=by
  obtain ⟨hU,hV⟩:=tubeCritical_positive_energy hp
  have hG:ContDiffAt ℝ ∞ (fun p:TubeCriticalParam=>p.1 5) p:=by fun_prop
  have hA:ContDiffAt ℝ ∞ (fun p:TubeCriticalParam=>Real.sqrt p.2.2.2.1) p:=
    (show ContDiffAt ℝ ∞ (fun p:TubeCriticalParam=>p.2.2.2.1) p from by fun_prop).sqrt hU.ne'
  have hB:ContDiffAt ℝ ∞ (fun p:TubeCriticalParam=>Real.sqrt p.2.2.2.2) p:=
    (show ContDiffAt ℝ ∞ (fun p:TubeCriticalParam=>p.2.2.2.2) p from by fun_prop).sqrt hV.ne'
  exact (hG.mul hA).mul hB

theorem tubeCriticalAmpParam_sign {e:ℝ} {positive:Bool} {p:TubeCriticalParam}
    (hp:p∈tubeCriticalDomain e positive):
    if positive then 0<tubeCriticalAmpParam p else tubeCriticalAmpParam p<0:=by
  obtain ⟨hU,hV⟩:=tubeCritical_positive_energy hp
  have hg:=hp.2.1
  unfold tubeCriticalAmpParam
  cases positive
  · simp only [Bool.false_eq_true,if_false] at hg ⊢
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hg (Real.sqrt_pos.2 hU)) (Real.sqrt_pos.2 hV)
  · simp only [if_true] at hg ⊢
    positivity

theorem tubeCriticalAmpParam_ne {e:ℝ} {positive:Bool} {p:TubeCriticalParam}
    (hp:p∈tubeCriticalDomain e positive):tubeCriticalAmpParam p≠0:=by
  have h:=tubeCriticalAmpParam_sign hp
  cases positive
  · simp at h
    exact ne_of_lt h
  · simp at h
    exact ne_of_gt h

theorem tubeCriticalDomain_open (e:ℝ) (positive:Bool):
    IsOpen (tubeCriticalDomain e positive):=by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hPoint:Continuous (fun p:TubeCriticalParam=>tubeCriticalRawPoint p 0):=
    tubeCriticalRawPoint_smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have hA:=tubeCriticalAmpParam_ne hp
  have hR:ContinuousAt (fun p:TubeCriticalParam=>p.2.1/tubeCriticalAmpParam p) p:=
    (by fun_prop : ContinuousAt (fun p:TubeCriticalParam=>p.2.1) p).div
      tubeCriticalAmpParam_continuous.continuousAt hA
  have hRatio:∀ᶠ p' in 𝓝 p,|p'.2.1/tubeCriticalAmpParam p'|<1/4:=
    hR.abs.eventually (gt_mem_nhds hp.2.2)
  have hSign:∀ᶠ p' in 𝓝 p,(if positive then 0<p'.1 5 else p'.1 5<0):=by
    have hg:ContinuousAt (fun p:TubeCriticalParam=>p.1 5) p:=by fun_prop
    cases positive
    · have hg0:p.1 5<0:=by simpa using hp.2.1
      simpa using hg.eventually (gt_mem_nhds hg0)
    · have hg0:0<p.1 5:=by simpa using hp.2.1
      simpa using hg.eventually (lt_mem_nhds hg0)
  have hSafe:IsOpen ((fun p:TubeCriticalParam=>tubeCriticalRawPoint p 0) ⁻¹' tubeHighChartOpen e):=
    (tubeHighChartOpen_isOpen e).preimage hPoint
  filter_upwards [hSafe.mem_nhds hp.1,hSign,hRatio] with p' hP hS hR
  exact ⟨hP,hS,hR⟩

theorem tubeCriticalBranch_smoothAt {e:ℝ} {positive:Bool} {p:TubeCriticalParam}
    (hp:p∈tubeCriticalDomain e positive) (flip:Bool):
    ContDiffAt ℝ ∞ (tubeCriticalBranch flip) p:=by
  have hA:=tubeCriticalAmpParam_ne hp
  have hr:|p.2.1/tubeCriticalAmpParam p|<1:=hp.2.2.trans (by norm_num)
  have hc:ContDiffAt ℝ ∞ (fun p:TubeCriticalParam=>(tubeCriticalAmpParam p,p.2.1)) p:=
    (tubeCriticalAmpParam_smoothAt hp).prodMk (by fun_prop)
  cases flip
  · exact (tubeAngularCritical0_smoothAt hA hr).comp p hc
  · have hh := (tubeAngularCriticalPi_smoothAt hA hr).comp p hc
    exact hh

theorem tubeCriticalSign_cases (positive flip:Bool):
    tubeCriticalSign positive flip=1∨tubeCriticalSign positive flip= -1:=by
  cases positive <;> cases flip <;> simp [tubeCriticalSign]

theorem tubeCriticalBranch_stationary_curvature {e:ℝ} {positive:Bool}
    {p:TubeCriticalParam} (hp:p∈tubeCriticalDomain e positive) (flip:Bool):
    tubeAngularPhaseD (tubeCriticalAmpParam p) p.2.1 (tubeCriticalBranch flip p)=0 ∧
      3*|tubeCriticalAmpParam p|/4≤
        tubeCriticalSign positive flip*tubeAngularPhaseDD (tubeCriticalAmpParam p) (tubeCriticalBranch flip p):=by
  have hA:=tubeCriticalAmpParam_ne hp
  have hr:=hp.2.2.le
  have hSign:=tubeCriticalAmpParam_sign hp
  have he0:tubeCriticalSign positive false=tubeAngularSign0 (tubeCriticalAmpParam p):=by
    unfold tubeCriticalSign tubeAngularSign0
    cases positive
    · simp at hSign
      simp [not_lt.mpr hSign.le]
    · simp at hSign
      simp [hSign]
  have hepi:tubeCriticalSign positive true=tubeAngularSignPi (tubeCriticalAmpParam p):=by
    unfold tubeAngularSignPi
    rw [←he0]
    cases positive <;> norm_num [tubeCriticalSign]
  cases flip
  · refine ⟨tubeAngularCritical0_stationary hA hr,?_⟩
    change 3*|tubeCriticalAmpParam p|/4≤tubeCriticalSign positive false*
      tubeAngularPhaseDD (tubeCriticalAmpParam p) (tubeAngularCritical0 (tubeCriticalAmpParam p) p.2.1)
    rw [he0]
    exact tubeAngularSign0_curvature hr
  · refine ⟨tubeAngularCriticalPi_stationary hA hr,?_⟩
    change 3*|tubeCriticalAmpParam p|/4≤tubeCriticalSign positive true*
      tubeAngularPhaseDD (tubeCriticalAmpParam p) (tubeAngularCriticalPi (tubeCriticalAmpParam p) p.2.1)
    rw [hepi]
    exact tubeAngularSignPi_curvature hr

theorem tubeCriticalMorseCoord_smooth {e:ℝ} {positive:Bool} (flip:Bool):
    ContDiffOn ℝ ∞ (tubeCriticalMorseCoord positive flip)
      (tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4)):=by
  intro p hp
  have hA:=tubeCriticalAmpParam_ne hp.1
  have hσ:=tubeCriticalSign_cases positive flip
  have hc:=tubeCriticalBranch_stationary_curvature hp.1 flip
  have hu:|p.2|≤1/4:=(abs_lt.mpr hp.2).le
  have hP:ContDiffAt ℝ ∞
      (fun p:TubeCriticalParam×ℝ=>((tubeCriticalAmpParam p.1,tubeCriticalBranch flip p.1),p.2)) p:=
    (((tubeCriticalAmpParam_smoothAt hp.1).comp p contDiffAt_fst).prodMk
      ((tubeCriticalBranch_smoothAt hp.1 flip).comp p contDiffAt_fst)).prodMk contDiffAt_snd
  have hQ:=tubeAngularQuadraticWeight_smooth.contDiffAt.comp p hP
  have hQ':ContDiffAt ℝ ∞ (fun p:TubeCriticalParam×ℝ=>tubeCriticalSign positive flip*
      tubeAngularQuadraticWeight (tubeCriticalAmpParam p.1) (tubeCriticalBranch flip p.1) p.2) p:=
    hQ.const_smul (tubeCriticalSign positive flip)
  have hPos:0<tubeCriticalSign positive flip*
      tubeAngularQuadraticWeight (tubeCriticalAmpParam p.1) (tubeCriticalBranch flip p.1) p.2:=
    (div_pos (abs_pos.mpr hA) (by norm_num : (0:ℝ)<2)).trans_le
      (tubeAngularQuadraticWeight_signed_bounds hσ hc.2 hu).1
  exact (contDiffAt_snd.mul (hQ'.sqrt hPos.ne')).contDiffWithinAt

theorem tubeCriticalMorseCoord_phase_exact {e:ℝ} {positive:Bool} (flip:Bool)
    {p:TubeCriticalParam} (hp:p∈tubeCriticalDomain e positive)
    {u:ℝ} (hu:|u|≤1/4):
    tubeAngularPhase (tubeCriticalAmpParam p) p.2.1 (tubeCriticalBranch flip p+u)-
      tubeAngularPhase (tubeCriticalAmpParam p) p.2.1 (tubeCriticalBranch flip p)=
      tubeCriticalSign positive flip*(tubeCriticalMorseCoord positive flip (p,u))^2/2:=by
  obtain ⟨h0,hcurv⟩:=tubeCriticalBranch_stationary_curvature hp flip
  exact tubeAngularMorse_exact (tubeCriticalAmpParam_ne hp) (tubeCriticalSign_cases positive flip) h0 hcurv hu

theorem tubeCriticalMorseCoord_jacobian_positive {e:ℝ} {positive:Bool} (flip:Bool)
    {p:TubeCriticalParam×ℝ}
    (hp:p∈tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4)):
    Real.sqrt |tubeCriticalAmpParam p.1|/2≤
      tubeChartJacobian (tubeCriticalMorseCoord positive flip) p:=by
  obtain ⟨h0,hcurv⟩:=tubeCriticalBranch_stationary_curvature hp.1 flip
  have hU: IsOpen (tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4)):=
    (tubeCriticalDomain_open e positive).prod isOpen_Ioo
  have hAt:ContDiffAt ℝ ∞ (tubeCriticalMorseCoord positive flip) p:=
    ((tubeCriticalMorseCoord_smooth flip) p hp).contDiffAt (hU.mem_nhds hp)
  unfold tubeChartJacobian
  rw [tubeTriangular_derivative_second (hAt.differentiableAt (by simp))]
  have hEq : (fun t : ℝ => tubeCriticalMorseCoord positive flip (p.1,t)) =
      tubeAngularMorse (tubeCriticalAmpParam p.1) (tubeCriticalBranch flip p.1)
        (tubeCriticalSign positive flip) := by
    funext t
    rfl
  rw [hEq]
  have hl := tubeAngularMorse_deriv_lower (u:=p.2) (tubeCriticalAmpParam_ne hp.1)
    (tubeCriticalSign_cases positive flip) h0 hcurv (abs_lt.mpr hp.2)
  exact hl

theorem tubeCriticalMorseCoord_strictMono {e:ℝ} {positive:Bool} (flip:Bool)
    {p:TubeCriticalParam} (hp:p∈tubeCriticalDomain e positive):
    StrictMonoOn (fun u=>tubeCriticalMorseCoord positive flip (p,u))
      (Ioo (-(1/4:ℝ)) (1/4)):=by
  obtain ⟨h0,hcurv⟩:=tubeCriticalBranch_stationary_curvature hp flip
  have hEq : (fun t : ℝ => tubeCriticalMorseCoord positive flip (p,t)) =
      tubeAngularMorse (tubeCriticalAmpParam p) (tubeCriticalBranch flip p)
        (tubeCriticalSign positive flip) := by
    funext t
    rfl
  rw [hEq]
  have hm := tubeAngularMorse_strictMono (tubeCriticalAmpParam_ne hp)
    (tubeCriticalSign_cases positive flip) h0 hcurv
  exact hm

/-- Actual global inverse on the monotone critical chart, preserving
every joint parameter including ν and the six scale coordinates. -/
theorem tubeCriticalMorseCoord_globalInverse (e:ℝ) (positive flip:Bool):
    let U:=tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4)
    let v:=tubeCriticalMorseCoord positive flip
    let R:=tubeTriangular v '' U
    ∃ G:TubeCriticalParam×ℝ→TubeCriticalParam×ℝ, IsOpen R ∧
      (∀x∈U,G (tubeTriangular v x)=x) ∧
      (∀y∈R,G y∈U ∧tubeTriangular v (G y)=y) ∧
      (∀y∈R,(G y).1=y.1) ∧ContDiffOn ℝ ∞ G R:=by
  intro U v R
  have hOpen:IsOpen U:=(tubeCriticalDomain_open e positive).prod isOpen_Ioo
  have hAt(x:TubeCriticalParam×ℝ)(hx:x∈U):ContDiffAt ℝ ∞ v x:=
    ((tubeCriticalMorseCoord_smooth flip) x hx).contDiffAt (hOpen.mem_nhds hx)
  have hDer(x:TubeCriticalParam×ℝ)(hx:x∈U):deriv (fun t=>v (x.1,t)) x.2≠0:=by
    rw [←tubeTriangular_derivative_second ((hAt x hx).differentiableAt (by simp))]
    exact ((div_pos (Real.sqrt_pos.2 (abs_pos.mpr (tubeCriticalAmpParam_ne hx.1))) (by norm_num : (0:ℝ)<2)).trans_le
      (tubeCriticalMorseCoord_jacobian_positive flip hx)).ne'
  exact tubeTriangular_globalInverse v (tubeCriticalDomain_open e positive) isOpen_Ioo
    hAt hDer (fun p hp=>tubeCriticalMorseCoord_strictMono flip hp)


/-- The actual physical chart point uses θ=c+u. Its normalized scalar,
positive energies, and mixed denominator domain are unchanged by the
angular offset. -/
theorem tubeCriticalPhysicalPoint_smooth {e:ℝ} {positive:Bool} (flip:Bool):
    ContDiffOn ℝ ∞ (tubeCriticalPhysicalPoint flip)
      (tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4)):=by
  intro x hx
  have hc:ContDiffAt ℝ ∞ (fun x:TubeCriticalParam×ℝ=>tubeCriticalBranch flip x.1) x:=
    (tubeCriticalBranch_smoothAt hx.1 flip).comp x contDiffAt_fst
  have hArg:ContDiffAt ℝ ∞ (fun x:TubeCriticalParam×ℝ=>(x.1,tubeCriticalBranch flip x.1+x.2)) x:=
    contDiffAt_fst.prodMk (hc.add contDiffAt_snd)
  exact (tubeCriticalRawPoint_smooth.contDiffAt.comp x hArg).contDiffWithinAt

theorem tubeCriticalPhysicalPoint_mapsTo {e:ℝ} {positive:Bool} (flip:Bool):
    MapsTo (tubeCriticalPhysicalPoint flip)
      (tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4)) (tubeHighChartOpen e):=
  fun _ hx=>tubeCriticalRawPoint_safe hx.1.1 _

/-- Compact physical mask inside the actual critical offset chart:
the globally smooth amplitude has exact support image, and the
Jacobian of the actual Morse coordinate occurs only once. -/
theorem tubeCriticalMorse_compactExtension (e:ℝ) (positive flip:Bool)
    {K:Set (TubeCriticalParam×ℝ)} (hK:IsCompact K)
    (hKU:K⊆tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4))
    (f:TubeCriticalParam×ℝ→ℂ)
    (hf:ContDiffOn ℝ ∞ f (tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4)))
    (hf0:∀x∈tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4),x∉K→f x=0):
    let U:=tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4)
    let v:=tubeCriticalMorseCoord positive flip
    let R:=tubeTriangular v '' U
    let K':=tubeTriangular v '' K
    ∃ (H:TubeCriticalParam×ℝ→ℂ) (M:ℝ),ContDiff ℝ ∞ H ∧ IsCompact K' ∧ K'⊆R ∧
      Function.support H⊆K' ∧ 0<M ∧
      (∀ p w,w∉Icc (-M) M→H (p,w)=0) ∧
      (∀ x∈U,H (tubeTriangular v x)*(tubeChartJacobian v x:ℂ)=f x):=by
  intro U v R K'
  have hJ(x:TubeCriticalParam×ℝ)(hx:x∈U):0<tubeChartJacobian v x:=
    (div_pos (Real.sqrt_pos.2 (abs_pos.mpr (tubeCriticalAmpParam_ne hx.1))) (by norm_num : (0:ℝ)<2)).trans_le
      (tubeCriticalMorseCoord_jacobian_positive flip hx)
  exact tube_joint_morse_compact_extension v (tubeCriticalDomain_open e positive) isOpen_Ioo
    (tubeCriticalMorseCoord_smooth flip) hJ
    (fun p hp=>tubeCriticalMorseCoord_strictMono flip hp) hK hKU f hf hf0

#print axioms tubeCriticalPhysicalPoint_smooth
#print axioms tubeCriticalPhysicalPoint_mapsTo
#print axioms tubeCriticalMorse_compactExtension
#print axioms tubeCriticalRawPoint_coordinates
#print axioms tubeCriticalRawPoint_smooth
#print axioms tubeCriticalRawPoint_safe
#print axioms tubeCriticalDomain_open
#print axioms tubeCriticalBranch_smoothAt
#print axioms tubeCriticalBranch_stationary_curvature
#print axioms tubeCriticalMorseCoord_smooth
#print axioms tubeCriticalMorseCoord_phase_exact
#print axioms tubeCriticalMorseCoord_jacobian_positive
#print axioms tubeCriticalMorseCoord_strictMono
#print axioms tubeCriticalMorseCoord_globalInverse
end Wigner.Opposing.Tube
