module
public import WignerOpposingTubeEqualEnergyAngularJoinDot
@[expose] public section

/-! Actual positive energy-shell continuity of the critical branch
integrals with their moving critical endpoints, and of the full or
remainder nonstationary circle. Shift each critical collar to the
fixed interval [-1/4,1/4] before applying compact parametric
integration. No totalized unphysical square root or division is
used in the continuity proof. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff Flandrin.OpposingTemporal.Stationary
open scoped ContDiff Interval Topology
attribute [local instance] Measure.Subtype.measureSpace

theorem tubeCriticalRawBranch_shifted
    (high flip:Bool) (e L Q:ℝ) (j:ℕ) (χ:ℝ→ℂ)
    (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) (σ q η g μ ν z w t:ℝ):
    let p:=tubeCriticalPacketParam (tubeFixedScale σ q η g) ν (w,(z,t))
    let c:=tubeCriticalBranch flip p
    tubeCriticalRawBranchAmplitude high flip e L Q j χ ζ FreqMid D E σ q η g μ ν z w t=
      ∫ u in (-(1/4:ℝ))..(1/4:ℝ),
        wave (μ*tubeAngularPhase (tubeCriticalAmpParam p) ν (c+u))*
          tubeNonstatBase high e L Q j χ ζ FreqMid D E σ q η g ((w,(z,t)),c+u)*
          (tubeCriticalPartitionWeight flip (p,u):ℂ):=by
  intro p c
  let F:=fun θ:ℝ=>wave (μ*tubeAngularPhase (tubeCriticalAmpParam p) ν θ)*
    tubeNonstatBase high e L Q j χ ζ FreqMid D E σ q η g ((w,(z,t)),θ)*
      (tubeCriticalPartitionWeight flip (p,θ-c):ℂ)
  have he:(∫ u in (-(1/4:ℝ))..(1/4:ℝ),F (u+c))=
      ∫ θ in c-1/4..c+1/4,F θ:=by
    simpa only [show -(1/4:ℝ)+c=c-1/4 by ring,add_comm (1/4:ℝ) c] using
      intervalIntegral.integral_comp_add_right (a:=-(1/4:ℝ)) (b:=1/4) (f:=F) c
  change (∫ θ in c-1/4..c+1/4,F θ)=_
  rw [←he]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only [F]
  rw [add_comm u c,show c+u-c=u by ring]

/-- Continuous signed critical centers and the three partition
weights for any continuous nonzero angular A on a parameter set. -/
theorem tube_angular_masks_continuous_param {X:Type*} [TopologicalSpace X]
    {A:X→ℝ} (hA:Continuous A) (hA0:∀x,A x≠0) (ν:ℝ):
    (∀ flip:Bool,Continuous (fun x:X=>if flip then tubeAngularCriticalPi (A x) ν
      else tubeAngularCritical0 (A x) ν)) ∧
    Continuous (fun y:X×ℝ=>tubeAngularMask0Dot (A y.1) ν y.2) ∧
    Continuous (fun y:X×ℝ=>tubeAngularMaskPiDot (A y.1) ν y.2) ∧
    Continuous (fun y:X×ℝ=>tubeAngularMaskRestDot (A y.1) ν y.2):=by
  have h0:Continuous (fun x:X=>tubeAngularCritical0 (A x) ν):=by
    unfold tubeAngularCritical0
    exact Real.continuous_arcsin.comp (continuous_const.div hA hA0)
  have hπ:Continuous (fun x:X=>tubeAngularCriticalPi (A x) ν):=by
    unfold tubeAngularCriticalPi
    exact continuous_const.sub h0
  have hm0:Continuous (fun y:X×ℝ=>tubeAngularMask0Dot (A y.1) ν y.2):=by
    have hp : Continuous (fun y : X × ℝ => (tubeAngularCritical0 (A y.1) ν,y.2)) :=
      (h0.comp continuous_fst).prodMk continuous_snd
    have hpatch := tube_angular_patch_smooth_dot.continuous.comp hp
    exact hpatch
  have hmp:Continuous (fun y:X×ℝ=>tubeAngularPatchDot (tubeAngularCriticalPi (A y.1) ν) y.2):=by
    have hp : Continuous (fun y : X × ℝ => (tubeAngularCriticalPi (A y.1) ν,y.2)) :=
      (hπ.comp continuous_fst).prodMk continuous_snd
    have hpatch := tube_angular_patch_smooth_dot.continuous.comp hp
    exact hpatch
  have hmπ:Continuous (fun y:X×ℝ=>tubeAngularMaskPiDot (A y.1) ν y.2):=by
    unfold tubeAngularMaskPiDot
    exact (continuous_const.sub hm0).mul hmp
  have hmR:Continuous (fun y:X×ℝ=>tubeAngularMaskRestDot (A y.1) ν y.2):=by
    unfold tubeAngularMaskRestDot
    exact (continuous_const.sub hm0).mul (continuous_const.sub hmp)
  refine ⟨?_,hm0,hmπ,hmR⟩
  intro flip
  cases flip
  · exact h0
  · exact hπ

theorem tube_actual_critical_angular_continuous_input
    (high flip:Bool) (e L Q:ℝ) (j:ℕ) (χ:ℝ→ℂ)
    (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) (σ q η g μ ν:ℝ)
    {a b t:ℝ} (ha:0<a) (ht:0<t) (hg:g≠0)
    (hBase:Continuous (tubeNonstatBase high e L Q j χ ζ FreqMid D E σ q η g)):
    Continuous (fun x:ℝ×Icc a b=>tubeCriticalRawBranchAmplitude high flip e L Q j χ ζ FreqMid D E
      σ q η g μ ν x.1 x.2 t):=by
  let A:(ℝ×Icc a b)→ℝ:=fun x=>g*Real.sqrt t*Real.sqrt (x.2:ℝ)
  have hA:Continuous A:=by unfold A;fun_prop
  have hA0(x:(ℝ×Icc a b)):A x≠0:=by
    unfold A
    exact mul_ne_zero (mul_ne_zero hg (Real.sqrt_pos.2 ht).ne')
      (Real.sqrt_pos.2 (ha.trans_le x.2.property.1)).ne'
  obtain ⟨hCenter,hm0,hmπ,hmR⟩:=tube_angular_masks_continuous_param hA hA0 ν
  let c:(ℝ×Icc a b)→ℝ:=fun x=>if flip then tubeAngularCriticalPi (A x) ν else tubeAngularCritical0 (A x) ν
  let θ:(ℝ×Icc a b)×ℝ→ℝ:=fun y=>c y.1+y.2
  have hθ:Continuous θ:=((hCenter flip).comp continuous_fst).add continuous_snd
  let P:(ℝ×Icc a b)×ℝ→TubeCriticalParam:=fun y=>
    tubeCriticalPacketParam (tubeFixedScale σ q η g) ν ((y.1.2:ℝ),(y.1.1,t))
  have hM:Continuous (fun y:(ℝ×Icc a b)×ℝ=>tubeCriticalPartitionWeight flip (P y,y.2)):=by
    have he:(fun y:(ℝ×Icc a b)×ℝ=>tubeCriticalPartitionWeight flip (P y,y.2))=
        fun y=>if flip then tubeAngularMaskPiDot (A y.1) ν (θ y)
          else tubeAngularMask0Dot (A y.1) ν (θ y):=by
      funext y
      unfold tubeCriticalPartitionWeight
      rfl
    rw [he]
    cases flip
    · have hc := hm0.comp (continuous_fst.prodMk hθ)
      exact hc
    · have hc := hmπ.comp (continuous_fst.prodMk hθ)
      exact hc
  let F:(ℝ×Icc a b)→ℝ→ℂ:=fun x u=>wave (μ*tubeAngularPhase (A x) ν (θ (x,u)))*
    tubeNonstatBase high e L Q j χ ζ FreqMid D E σ q η g (((x.2:ℝ),(x.1,t)),θ (x,u))*
      (tubeCriticalPartitionWeight flip (P (x,u),u):ℂ)
  have hW:Continuous (fun y:(ℝ×Icc a b)×ℝ=>wave (μ*tubeAngularPhase (A y.1) ν (θ y))):=by
    unfold wave tubeAngularPhase
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (((hA.comp continuous_fst).mul (Real.continuous_cos.comp hθ)).sub (continuous_const.mul hθ)))).mul continuous_const)
  have hF:Continuous (Function.uncurry F):=
    (hW.mul (hBase.comp (by fun_prop))).mul (Complex.ofRealCLM.continuous.comp hM)
  have hI:=intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hF (-(1/4:ℝ)) (1/4:ℝ)
  convert hI using 1
  funext x
  exact tubeCriticalRawBranch_shifted high flip e L Q j χ ζ FreqMid D E σ q η g μ ν x.1 x.2 t

theorem tube_actual_nonstat_angular_continuous_input
    (high large:Bool) (e L Q:ℝ) (j:ℕ) (χ:ℝ→ℂ)
    (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ)
    {ηmax gmin G νmax rmax a b t:ℝ}
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax)
    (ha:0<a) (ht:0<t) (hg:i.g≠0)
    (hBase:Continuous (tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/i.R) i.q i.η i.g)):
    Continuous (fun x:ℝ×Icc a b=>tubeNonstatRawTemporalAmplitude high large e L Q j χ ζ FreqMid D E i x.1 x.2 t):=by
  let A:(ℝ×Icc a b)→ℝ:=fun x=>i.g*Real.sqrt t*Real.sqrt (x.2:ℝ)
  have hA:Continuous A:=by unfold A;fun_prop
  have hA0(x:(ℝ×Icc a b)):A x≠0:=mul_ne_zero (mul_ne_zero hg (Real.sqrt_pos.2 ht).ne')
      (Real.sqrt_pos.2 (ha.trans_le x.2.property.1)).ne'
  have hM:Continuous (fun y:(ℝ×Icc a b)×ℝ=>if large then (1:ℝ) else
      tubeAngularMaskRestDot (A y.1) ((i.n:ℝ)/tubeNonstatMu i) y.2):=by
    cases large
    · exact (tube_angular_masks_continuous_param hA hA0 _).2.2.2
    · exact continuous_const
  let F:(ℝ×Icc a b)→ℝ→ℂ:=fun x θ=>tubeNonstatPhysicalAngularPoint high large e L Q j χ ζ FreqMid D E i
    ((x.2:ℝ),(x.1,t)) θ
  have hW:Continuous (fun y:(ℝ×Icc a b)×ℝ=>Complex.exp (Complex.I*
      ((tubeNonstatMu i*A y.1*Real.cos y.2-(i.n:ℝ)*y.2:ℝ):ℂ))):=by
    fun_prop
  have hF:Continuous (Function.uncurry F):=
    ((hBase.comp (by fun_prop)).mul (Complex.ofRealCLM.continuous.comp hM)).mul hW
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 (2*Real.pi)

#print axioms tubeCriticalRawBranch_shifted
#print axioms tube_angular_masks_continuous_param
#print axioms tube_actual_critical_angular_continuous_input
#print axioms tube_actual_nonstat_angular_continuous_input
end Wigner.Opposing.Tube
