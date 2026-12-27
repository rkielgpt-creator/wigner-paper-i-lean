module
public import WignerOpposingTubeNonstationaryNormalizedJetDot
public import WignerOpposingTubeAngularPartitionDot
public import WignerOpposingTubeAffineSliceDot
public import Mathlib.Analysis.SpecialFunctions.Sqrt
@[expose] public section

/-! Actual small-index complement and large-index normalized
angular phases, with a globally smooth positive-energy square-root
extension equal to the true square root on the physical energy
collar. Large index uses μ/n∈[0,rmax], never unbounded n/μ. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set
open scoped ContDiff Topology

/-- Literal author's free ordering w,z,t; reducibly the same
product type used in the critical Fresnel Packet. -/
abbrev TubeNonstatFreeCoord:=ℝ×(ℝ×ℝ)

def tubePositiveRoot (ε y:ℝ):ℝ :=
  Real.sqrt (ε+(y-ε)*Real.smoothTransition ((y-ε)/ε))

theorem tubePositiveRoot_arg_pos {ε:ℝ} (hε:0<ε) (y:ℝ):
    ε≤ε+(y-ε)*Real.smoothTransition ((y-ε)/ε):=by
  by_cases hy:y≤ε
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) hε.le),mul_zero,add_zero]
  · exact le_add_of_nonneg_right (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _))

theorem tubePositiveRoot_smooth {ε:ℝ} (hε:0<ε):
    ContDiff ℝ ∞ (tubePositiveRoot ε):=by
  unfold tubePositiveRoot
  have hF:ContDiff ℝ ∞ (fun y:ℝ=>ε+(y-ε)*Real.smoothTransition ((y-ε)/ε)):=
    contDiff_const.add ((contDiff_id.sub contDiff_const).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))
  exact hF.sqrt (fun y=>(hε.trans_le (tubePositiveRoot_arg_pos hε y)).ne')

theorem tubePositiveRoot_lower {ε:ℝ} (hε:0<ε) (y:ℝ):
    Real.sqrt ε≤tubePositiveRoot ε y:=Real.sqrt_le_sqrt (tubePositiveRoot_arg_pos hε y)

theorem tubePositiveRoot_exact {ε y:ℝ} (hε:0<ε) (hy:2*ε≤y):
    tubePositiveRoot ε y=Real.sqrt y:=by
  have harg:1≤(y-ε)/ε:=(le_div_iff₀ hε).2 (by linarith)
  unfold tubePositiveRoot
  rw [Real.smoothTransition.one_of_one_le harg,mul_one]
  congr 1
  ring

def tubeNonstatA (ε g:ℝ) (x:TubeNonstatFreeCoord):ℝ :=
  g*tubePositiveRoot ε x.2.2*tubePositiveRoot ε x.1

theorem tubeNonstatA_joint_smooth {ε:ℝ} (hε:0<ε):
    ContDiff ℝ ∞ (fun y:ℝ×TubeNonstatFreeCoord=>tubeNonstatA ε y.1 y.2):=by
  unfold tubeNonstatA
  exact (contDiff_fst.mul ((tubePositiveRoot_smooth hε).comp (by fun_prop))).mul
    ((tubePositiveRoot_smooth hε).comp (by fun_prop))

theorem tubeNonstatA_exact {ε g:ℝ} (hε:0<ε) (x:TubeNonstatFreeCoord)
    (hU:2*ε≤x.2.2) (hV:2*ε≤x.1):
    tubeNonstatA ε g x=g*Real.sqrt x.2.2*Real.sqrt x.1:=by
  simp [tubeNonstatA,tubePositiveRoot_exact hε hU,tubePositiveRoot_exact hε hV]

theorem tubeNonstatA_lower {ε g₀ g:ℝ} (hε:0<ε) (hg₀:0<g₀)
    (hg:g₀≤|g|) (x:TubeNonstatFreeCoord):
    g₀*ε≤|tubeNonstatA ε g x|:=by
  unfold tubeNonstatA
  have hU:0≤tubePositiveRoot ε x.2.2:=(Real.sqrt_nonneg _).trans (tubePositiveRoot_lower hε _)
  have hV:0≤tubePositiveRoot ε x.1:=(Real.sqrt_nonneg _).trans (tubePositiveRoot_lower hε _)
  rw [abs_mul,abs_mul,abs_of_nonneg hU,abs_of_nonneg hV]
  calc
    _=g₀*Real.sqrt ε*Real.sqrt ε:=by rw [mul_assoc,←sq,Real.sq_sqrt hε.le]
    _≤_:=mul_le_mul (mul_le_mul hg (tubePositiveRoot_lower hε x.2.2)
      (Real.sqrt_nonneg _) (hg₀.le.trans hg)) (tubePositiveRoot_lower hε x.1)
      (Real.sqrt_nonneg _) (by positivity)

def tubeNonstatPhase (large:Bool) (ε g r:ℝ) (y:TubeNonstatFreeCoord×ℝ):ℝ :=
  if large then r*tubeNonstatA ε g y.1*Real.cos y.2-y.2
  else tubeNonstatA ε g y.1*Real.cos y.2-r*y.2

def tubeNonstatSlope (large:Bool) (ε g r:ℝ) (y:TubeNonstatFreeCoord×ℝ):ℝ :=
  if large then -(r*tubeNonstatA ε g y.1)*Real.sin y.2-1
  else -tubeNonstatA ε g y.1*Real.sin y.2-r

theorem tubeNonstatPhase_joint_smooth (large:Bool) {ε:ℝ} (hε:0<ε):
    ContDiff ℝ ∞ (fun p:(ℝ×ℝ)×(TubeNonstatFreeCoord×ℝ)=>
      tubeNonstatPhase large ε p.1.1 p.1.2 p.2):=by
  have hA:ContDiff ℝ ∞ (fun p:(ℝ×ℝ)×(TubeNonstatFreeCoord×ℝ)=>tubeNonstatA ε p.1.1 p.2.1):=
    (tubeNonstatA_joint_smooth hε).comp
      (show ContDiff ℝ ∞ (fun p:(ℝ×ℝ)×(TubeNonstatFreeCoord×ℝ)=>(p.1.1,p.2.1)) from by fun_prop)
  have hθ:ContDiff ℝ ∞ (fun p:(ℝ×ℝ)×(TubeNonstatFreeCoord×ℝ)=>p.2.2):=by fun_prop
  have hr:ContDiff ℝ ∞ (fun p:(ℝ×ℝ)×(TubeNonstatFreeCoord×ℝ)=>p.1.2):=by fun_prop
  cases large
  · exact (hA.mul hθ.cos).sub (hr.mul hθ)
  · exact ((hr.mul hA).mul hθ.cos).sub hθ

theorem tubeNonstatSlope_joint_smooth (large:Bool) {ε:ℝ} (hε:0<ε):
    ContDiff ℝ ∞ (fun p:(ℝ×ℝ)×(TubeNonstatFreeCoord×ℝ)=>
      tubeNonstatSlope large ε p.1.1 p.1.2 p.2):=by
  have hA:ContDiff ℝ ∞ (fun p:(ℝ×ℝ)×(TubeNonstatFreeCoord×ℝ)=>tubeNonstatA ε p.1.1 p.2.1):=
    (tubeNonstatA_joint_smooth hε).comp
      (show ContDiff ℝ ∞ (fun p:(ℝ×ℝ)×(TubeNonstatFreeCoord×ℝ)=>(p.1.1,p.2.1)) from by fun_prop)
  have hθ:ContDiff ℝ ∞ (fun p:(ℝ×ℝ)×(TubeNonstatFreeCoord×ℝ)=>p.2.2):=by fun_prop
  have hr:ContDiff ℝ ∞ (fun p:(ℝ×ℝ)×(TubeNonstatFreeCoord×ℝ)=>p.1.2):=by fun_prop
  cases large
  · exact (hA.neg.mul hθ.sin).sub hr
  · exact ((hr.mul hA).neg.mul hθ.sin).sub contDiff_const

theorem tubeNonstatPhase_derivative (large:Bool) (ε g r:ℝ) (x:TubeNonstatFreeCoord) (θ:ℝ):
    HasDerivAt (fun u=>tubeNonstatPhase large ε g r (x,u))
      (tubeNonstatSlope large ε g r (x,θ)) θ:=by
  cases large
  · change HasDerivAt (fun u=>tubeNonstatA ε g x*Real.cos u-r*u)
      (-tubeNonstatA ε g x*Real.sin θ-r) θ
    have h:=((Real.hasDerivAt_cos θ).const_mul (tubeNonstatA ε g x)).sub
      ((hasDerivAt_id θ).const_mul r)
    convert h using 1
    all_goals first | rfl | ring
  · change HasDerivAt (fun u=>r*tubeNonstatA ε g x*Real.cos u-u)
      (-(r*tubeNonstatA ε g x)*Real.sin θ-1) θ
    have h:=((Real.hasDerivAt_cos θ).const_mul (r*tubeNonstatA ε g x)).sub
      (hasDerivAt_id θ)
    convert h using 1
    all_goals first | rfl | ring

theorem tubeNonstatSlope_periodic (large:Bool) (ε g r:ℝ) (x:TubeNonstatFreeCoord):
    Function.Periodic (fun θ=>tubeNonstatSlope large ε g r (x,θ)) (2*Real.pi):=by
  intro θ
  cases large <;> simp [tubeNonstatSlope,Real.sin_add_two_pi]

theorem tubeNonstatSmall_wave_periodic (ε g μ:ℝ) (hμ:μ≠0) (n:ℕ) (x:TubeNonstatFreeCoord):
    Function.Periodic (fun θ=>tubeAngularExp μ (tubeNonstatPhase false ε g ((n:ℝ)/μ) (x,θ)))
      (2*Real.pi):=by
  simpa [tubeAngularExp,tubeNonstatPhase,tubeAngularPhase,mul_assoc,mul_comm,mul_left_comm] using
    tube_angular_phase_exp_periodic_dot (tubeNonstatA ε g x) μ hμ n

theorem tubeNonstatLarge_wave_periodic (ε g r:ℝ) {n:ℕ} (hn:0<n) (x:TubeNonstatFreeCoord):
    Function.Periodic (fun θ=>tubeAngularExp (n:ℝ) (tubeNonstatPhase true ε g r (x,θ)))
      (2*Real.pi):=by
  have hn':(n:ℝ)≠0:=by exact_mod_cast hn.ne'
  simpa [tubeAngularExp,tubeNonstatPhase,tubeAngularPhase,div_self hn',mul_assoc,mul_comm,mul_left_comm] using
    tube_angular_phase_exp_periodic_dot (r*tubeNonstatA ε g x) (n:ℝ) hn' n

def tubeNonstatRestMask (ε g ν:ℝ) (y:TubeNonstatFreeCoord×ℝ):ℝ :=
  tubeAngularMaskRestDot (tubeNonstatA ε g y.1) ν y.2

theorem tubeNonstatSmall_ratio_global {ε g₀ g ν νmax:ℝ}
    (hε:0<ε) (hg₀:0<g₀) (hg:g₀≤|g|) (hν:0≤ν) (hν' :ν≤νmax)
    (hνmax:νmax<g₀*ε/4) (x:TubeNonstatFreeCoord):
    tubeNonstatA ε g x≠0 ∧ |ν/tubeNonstatA ε g x|<1/4:=by
  have hA:=tubeNonstatA_lower hε hg₀ hg x
  have hA0 : 0 < |tubeNonstatA ε g x| :=(show 0<g₀*ε by positivity).trans_le hA
  refine ⟨abs_pos.mp hA0,?_⟩
  rw [abs_div,abs_of_nonneg hν]
  apply (div_lt_iff₀ hA0).2
  linarith

theorem tubeNonstatRestMask_smooth {ε g₀ g ν νmax:ℝ}
    (hε:0<ε) (hg₀:0<g₀) (hg:g₀≤|g|) (hν:0≤ν) (hν' :ν≤νmax)
    (hνmax:νmax<g₀*ε/4):
    ContDiff ℝ ∞ (tubeNonstatRestMask ε g ν):=by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  obtain ⟨hA,hνA⟩:=tubeNonstatSmall_ratio_global hε hg₀ hg hν hν' hνmax y.1
  obtain ⟨_,_,hRest⟩:=tube_angular_partition_smoothAt_dot (θ:=y.2) hA (hνA.trans (by norm_num))
  have ha:ContDiff ℝ ∞ (fun y:TubeNonstatFreeCoord×ℝ=>tubeNonstatA ε g y.1):=
    (tubeNonstatA_joint_smooth hε).comp
      (show ContDiff ℝ ∞ (fun y:TubeNonstatFreeCoord×ℝ=>(g,y.1)) from by fun_prop)
  exact hRest.comp y ((ha.contDiffAt.prodMk contDiffAt_const).prodMk contDiffAt_snd)

theorem tubeNonstatRestMask_periodic (ε g ν:ℝ) (x:TubeNonstatFreeCoord):
    Function.Periodic (fun θ=>tubeNonstatRestMask ε g ν (x,θ)) (2*Real.pi):=
  (tube_angular_partition_periodic_dot (tubeNonstatA ε g x) ν).2.2

theorem tubeNonstatSmallRest_slope_guard {ε g₀ g ν νmax:ℝ}
    (hε:0<ε) (hg₀:0<g₀) (hg:g₀≤|g|) (hν:0≤ν) (hν' :ν≤νmax)
    (hνmax:νmax<g₀*ε/4) {y:TubeNonstatFreeCoord×ℝ} (hy:tubeNonstatRestMask ε g ν y≠0):
    2*(g₀*ε)*tubeAngularPartitionInnerDot≤|tubeNonstatSlope false ε g ν y|:=by
  obtain ⟨hA,hνA⟩:=tubeNonstatSmall_ratio_global hε hg₀ hg hν hν' hνmax y.1
  have hB:=tube_angular_partition_rest_deriv_dot hA hνA.le hy
  have hInner:0≤tubeAngularPartitionInnerDot:=sq_nonneg _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (tubeNonstatA_lower hε hg₀ hg y.1) (by norm_num)) hInner).trans ?_
  simpa [tubeNonstatSlope,tubeAngularPhaseD] using hB

theorem tubeNonstatLarge_slope_guard {ε g r:ℝ} {y:TubeNonstatFreeCoord×ℝ}
    (h:|r*tubeNonstatA ε g y.1|≤1/2):
    (1/2:ℝ)≤|tubeNonstatSlope true ε g r y|:=by
  have hS : |r*tubeNonstatA ε g y.1*Real.sin y.2| ≤ 1/2 := calc
    _ = |r*tubeNonstatA ε g y.1| * |Real.sin y.2| := by rw [abs_mul]
    _ ≤ |r*tubeNonstatA ε g y.1| * 1 :=mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
    _≤_:=by simpa using h
  have hh:= (abs_le.mp hS).1
  unfold tubeNonstatSlope
  simp only [ite_true]
  have hneg:-(r*tubeNonstatA ε g y.1)*Real.sin y.2-1≤ -(1/2:ℝ):=by linarith
  rw [abs_of_nonpos (hneg.trans (by norm_num))]
  linarith

def tubeNonstatReciprocal (large:Bool) (d ε g r:ℝ) (y:TubeNonstatFreeCoord×ℝ):ℝ :=
  tubeGuardedReciprocal d (tubeNonstatSlope large ε g r y)

theorem tubeNonstatReciprocal_joint_smooth (large:Bool) {d ε:ℝ} (hd:0<d) (hε:0<ε):
    ContDiff ℝ ∞ (fun y:(ℝ×ℝ)×(TubeNonstatFreeCoord×ℝ)=>
      tubeNonstatReciprocal large d ε y.1.1 y.1.2 y.2):=
  (tubeGuardedReciprocal_smooth hd).comp (tubeNonstatSlope_joint_smooth large hε)

theorem tubeNonstatReciprocal_periodic (large:Bool) (d ε g r:ℝ) (x:TubeNonstatFreeCoord):
    Function.Periodic (fun θ=>tubeNonstatReciprocal large d ε g r (x,θ)) (2*Real.pi):=by
  intro θ
  change tubeGuardedReciprocal d (tubeNonstatSlope large ε g r (x,θ+2*Real.pi))=
    tubeGuardedReciprocal d (tubeNonstatSlope large ε g r (x,θ))
  exact congrArg (tubeGuardedReciprocal d) (tubeNonstatSlope_periodic large ε g r x θ)

theorem tubeNonstatSmall_guarded_reciprocal_on_support {ε g₀ g ν νmax:ℝ}
    (hε:0<ε) (hg₀:0<g₀) (hg:g₀≤|g|) (hν:0≤ν) (hν':ν≤νmax)
    (hνmax:νmax<g₀*ε/4) (B₀:TubeNonstatFreeCoord×ℝ→ℂ):
    let B:=fun y=>B₀ y*(tubeNonstatRestMask ε g ν y:ℂ)
    let d:=2*(g₀*ε)*tubeAngularPartitionInnerDot
    0<d ∧∀ y∈tsupport B,
      tubeNonstatReciprocal false d ε g ν y*tubeNonstatSlope false ε g ν y=1:=by
  intro B d
  have hInner:0<tubeAngularPartitionInnerDot:=
    sq_pos_of_pos tube_angular_partition_sin_bounds_dot.1
  have hd:0<d:=by dsimp [d];positivity
  have hD:Continuous (tubeNonstatSlope false ε g ν):=
    (tubeNonstatSlope_joint_smooth false hε).continuous.comp
      (show Continuous (fun y:TubeNonstatFreeCoord×ℝ=>((g,ν),y)) from by fun_prop)
  have hClosed:IsClosed {y:TubeNonstatFreeCoord×ℝ|d≤|tubeNonstatSlope false ε g ν y|}:=
    isClosed_le continuous_const hD.abs
  have hS:Function.support B⊆{y|d≤|tubeNonstatSlope false ε g ν y|}:=by
    intro y hy
    have hRest:tubeNonstatRestMask ε g ν y≠0:=by
      by_contra h
      exact hy (by simp [B,h])
    exact tubeNonstatSmallRest_slope_guard hε hg₀ hg hν hν' hνmax hRest
  have hTS:tsupport B⊆{y|d≤|tubeNonstatSlope false ε g ν y|}:=
    closure_minimal hS hClosed
  exact ⟨hd,fun y hy=>tubeGuardedReciprocal_mul_exact hd (hTS hy)⟩

theorem tubeNonstatLarge_guarded_reciprocal_on_support {ε g r:ℝ}
    (B:TubeNonstatFreeCoord×ℝ→ℂ)
    (hGuard:∀y∈tsupport B,|r*tubeNonstatA ε g y.1|≤1/2):
    ∀y∈tsupport B,tubeNonstatReciprocal true (1/2) ε g r y*
      tubeNonstatSlope true ε g r y=1:=by
  intro y hy
  exact tubeGuardedReciprocal_mul_exact (by norm_num) (tubeNonstatLarge_slope_guard (hGuard y hy))

/-- Rest mask smooth jointly near all actual small-index normalized
parameters, not merely a family of independent θ masks. -/
theorem tubeNonstatRestMask_joint_smoothAt {ε g₀ g ν νmax:ℝ}
    (hε:0<ε) (hg₀:0<g₀) (hg:g₀≤|g|) (hν:0≤ν) (hν':ν≤νmax)
    (hνmax:νmax<g₀*ε/4) (y:TubeNonstatFreeCoord×ℝ):
    ContDiffAt ℝ ∞ (fun p:(ℝ×ℝ)×(TubeNonstatFreeCoord×ℝ)=>
      tubeNonstatRestMask ε p.1.1 p.1.2 p.2) ((g,ν),y):=by
  obtain ⟨hA,hνA⟩:=tubeNonstatSmall_ratio_global hε hg₀ hg hν hν' hνmax y.1
  obtain ⟨_,_,hRest⟩:=tube_angular_partition_smoothAt_dot (θ:=y.2) hA (hνA.trans (by norm_num))
  have hArg:ContDiff ℝ ∞ (fun p:(ℝ×ℝ)×(TubeNonstatFreeCoord×ℝ)=>
      ((tubeNonstatA ε p.1.1 p.2.1,p.1.2),p.2.2)):=
    (((tubeNonstatA_joint_smooth hε).comp
      (show ContDiff ℝ ∞ (fun p:(ℝ×ℝ)×(TubeNonstatFreeCoord×ℝ)=>(p.1.1,p.2.1)) from by fun_prop)).prodMk
      (show ContDiff ℝ ∞ (fun p:(ℝ×ℝ)×(TubeNonstatFreeCoord×ℝ)=>p.1.2) from by fun_prop)).prodMk
      (show ContDiff ℝ ∞ (fun p:(ℝ×ℝ)×(TubeNonstatFreeCoord×ℝ)=>p.2.2) from by fun_prop)
  have hArgAt : ContDiffAt ℝ ∞ (fun p:(ℝ×ℝ)×(TubeNonstatFreeCoord×ℝ)=>
       ((tubeNonstatA ε p.1.1 p.2.1,p.1.2),p.2.2)) ((g,ν),y) :=
    hArg.contDiffAt
  exact hRest.comp ((g,ν),y) hArgAt

def tubeNonstatParameterZeroIso : (TubeNonstatFreeCoord×ℝ)→ₗᵢ[ℝ]((ℝ×ℝ)×(TubeNonstatFreeCoord×ℝ)) where
  toLinearMap:=
    {toFun:=fun y=>(0,y)
     map_add':=by simp
     map_smul':=by simp}
  norm_map':=by intro y; simp [Prod.norm_def]

theorem tubeNonstat_fixed_jet_le {G:(ℝ×ℝ)×(TubeNonstatFreeCoord×ℝ)→ℝ}
    (p:ℝ×ℝ) (y:TubeNonstatFreeCoord×ℝ) (hG:ContDiffAt ℝ ∞ G (p,y)) (k:ℕ):
    ‖iteratedFDeriv ℝ k (fun u=>G (p,u)) y‖≤‖iteratedFDeriv ℝ k G (p,y)‖:=by
  have hEq(u:TubeNonstatFreeCoord×ℝ):(p,u)=((p,0):((ℝ×ℝ)×(TubeNonstatFreeCoord×ℝ)))+
      tubeNonstatParameterZeroIso u:=by simp [tubeNonstatParameterZeroIso]
  have h:=affineSlice_allJets_le_dot ((p,0):((ℝ×ℝ)×(TubeNonstatFreeCoord×ℝ))) tubeNonstatParameterZeroIso
    (f:=G) (x:=y) (by simpa only [←hEq] using hG)
  simpa only [←hEq] using h.2 k

theorem tubeNonstat_fixed_compact_jets
    (G:(ℝ×ℝ)×(TubeNonstatFreeCoord×ℝ)→ℝ)
    {S:Set (ℝ×ℝ)} {T:Set (TubeNonstatFreeCoord×ℝ)}
    (hS:IsCompact S) (hT:IsCompact T)
    (hG:∀p∈S,∀y∈T,ContDiffAt ℝ ∞ G (p,y)) (k:ℕ):
    ∃ C:ℝ,0<C ∧∀p∈S,∀y∈T,‖iteratedFDeriv ℝ k (fun u=>G (p,u)) y‖≤C:=by
  have hC:ContinuousOn (iteratedFDeriv ℝ k G) (S×ˢ T):=
    fun x hx=>((hG x.1 hx.1 x.2 hx.2).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  obtain ⟨C,hB⟩:=(hS.prod hT).exists_bound_of_continuousOn hC
  exact ⟨max 1 C,by positivity,fun p hp y hy=>
    (tubeNonstat_fixed_jet_le p y (hG p hp y hy) k).trans ((hB _ ⟨hp,hy⟩).trans (le_max_right _ _))⟩

#print axioms tubePositiveRoot_smooth
#print axioms tubePositiveRoot_exact
#print axioms tubeNonstatA_lower
#print axioms tubeNonstatPhase_joint_smooth
#print axioms tubeNonstatSlope_joint_smooth
#print axioms tubeNonstatPhase_derivative
#print axioms tubeNonstatSlope_periodic
#print axioms tubeNonstatSmall_wave_periodic
#print axioms tubeNonstatLarge_wave_periodic
#print axioms tubeNonstatRestMask_smooth
#print axioms tubeNonstatRestMask_periodic
#print axioms tubeNonstatSmallRest_slope_guard
#print axioms tubeNonstatLarge_slope_guard
#print axioms tubeNonstatReciprocal_joint_smooth
#print axioms tubeNonstatReciprocal_periodic
#print axioms tubeNonstatSmall_guarded_reciprocal_on_support
#print axioms tubeNonstatLarge_guarded_reciprocal_on_support
#print axioms tubeNonstatRestMask_joint_smoothAt
#print axioms tubeNonstat_fixed_jet_le
#print axioms tubeNonstat_fixed_compact_jets
end Wigner.Opposing.Tube
