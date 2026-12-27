module
public import WignerOpposingTubeActualCriticalPacketDot
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
@[expose] public section

/-! Exact critical angular integral and normalized temporal packet
amplitude. The original phase is split at its actual critical
value; one real Morse Jacobian is removed by substitution; the
signed chirp remains inside the angular integral. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory
open scoped ContDiff Interval Topology

theorem tube_complex_morse_change {l u:ℝ} {φ J:ℝ→ℝ}
    (hφ:∀θ∈uIcc l u,HasDerivAt φ (J θ) θ) (hJ:ContinuousOn J (uIcc l u))
    {G:ℝ→ℂ} (hG:Continuous G):
    (∫ θ in l..u,(J θ:ℂ)*G (φ θ))=∫ w in φ l..φ u,G w:=by
  simpa only [Function.comp_apply,Complex.real_smul] using
    intervalIntegral.integral_deriv_smul_comp hφ hJ hG

theorem tubeCriticalAngularPhase_factor {e μ:ℝ} {positive:Bool} (flip:Bool)
    {p:TubeCriticalParam} (hp:p∈tubeCriticalDomain e positive)
    {θ:ℝ} (hθ:|θ-tubeCriticalBranch flip p|≤1/4):
    Complex.exp (Complex.I*(μ:ℂ)*(tubeAngularPhase (tubeCriticalAmpParam p) p.2.1 θ:ℂ))=
      Complex.exp (Complex.I*(μ:ℂ)*(tubeAngularPhase (tubeCriticalAmpParam p) p.2.1
        (tubeCriticalBranch flip p):ℂ))*
      tubeGaussianChirp (tubeFresnelB (tubeCriticalSign positive flip*μ))
        (tubeCriticalAngleCoord positive flip p θ):=by
  have h:=tubeCriticalMorseCoord_phase_exact flip hp hθ
  have hcancel:tubeCriticalBranch flip p+(θ-tubeCriticalBranch flip p)=θ:=by ring
  rw [hcancel] at h
  have he:tubeAngularPhase (tubeCriticalAmpParam p) p.2.1 θ=
      tubeAngularPhase (tubeCriticalAmpParam p) p.2.1 (tubeCriticalBranch flip p)+
      tubeCriticalSign positive flip*(tubeCriticalAngleCoord positive flip p θ)^2/2:=by
    unfold tubeCriticalAngleCoord
    linarith [h]
  unfold tubeGaussianChirp tubeFresnelB
  rw [←Complex.exp_add,he]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 430000 in
/-- The actual critical phase integral with Ω=1 is exactly the critical
value factor times |signed μ|^{-1/2} times the genuine normalized
temporal Packet amplitude. No asymptotic or sign-dropping estimate
occurs in this identity. The collar contains full actual branch
support; the packet integrates the zero-extended Morse function. -/
theorem tube_actual_critical_angular_integral
    (high flip positive:Bool) (e L Q:ℝ) (j:ℕ) (χ:ℝ→ℂ)
    (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) (Ω:TubeCriticalParam→ℝ)
    {σ q η g μ ν:ℝ} (hμ:μ≠0)
    (x:TubePacketCoord) (H:TubeCriticalParam×ℝ→ℂ) (hH:ContDiff ℝ ∞ H)
    (hΩD:tsupport Ω⊆tubeCriticalDomain e positive)
    (hS:Function.support H⊆tubeTriangular (tubeCriticalMorseCoord positive flip) ''
      (tubeCriticalParamSupport e χ D E Ω×ˢ Icc (-(1/8:ℝ)) (1/8)))
    (hId:∀y∈tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4),
      H (tubeTriangular (tubeCriticalMorseCoord positive flip) y)*
        (tubeChartJacobian (tubeCriticalMorseCoord positive flip) y:ℂ)=
      tubeCriticalActualAmplitude high flip e L Q j q χ ζ FreqMid D E Ω y)
    (hp:tubeCriticalPacketParam (tubeFixedScale σ q η g) ν x∈tubeCriticalDomain e positive)
    (hΩ:Ω (tubeCriticalPacketParam (tubeFixedScale σ q η g) ν x)=1):
    let s:=tubeFixedScale σ q η g
    let p:=tubeCriticalPacketParam s ν x
    let c:=tubeCriticalBranch flip p
    let Lφ:=tubeCriticalSign positive flip*μ
    (∫ θ in c-3/16..c+3/16,
      Complex.exp (Complex.I*(μ:ℂ)*(tubeAngularPhase (tubeCriticalAmpParam p) ν θ:ℂ))*
      (tubeFixedDressedAmplitude high e L Q j χ ζ FreqMid D E (fun _=>1) σ q η g
        (tubeFreeEnergyAngle x.2.1 x.2.2 x.1 θ)*
        (tubeCriticalPartitionWeight flip (p,θ-c):ℂ)))=
      Complex.exp (Complex.I*(μ:ℂ)*(tubeAngularPhase (tubeCriticalAmpParam p) ν c:ℂ))*
      ((Real.sqrt |Lφ|)⁻¹ • tubeFresnelNormalizedAmplitude
        (tubeCriticalFixedMorseAmplitude s ν H) Lφ x.2.1 x.1 x.2.2):=by
  intro s p c Lφ
  let l:=c-3/16
  let u:=c+3/16
  let φ:=tubeCriticalAngleCoord positive flip p
  let J:=tubeCriticalAngleJac positive flip p
  let A:=Complex.exp (Complex.I*(μ:ℂ)*(tubeAngularPhase (tubeCriticalAmpParam p) ν c:ℂ))
  let F:=tubeCriticalFixedMorseAmplitude s ν H
  let G:ℝ→ℂ:=fun v=>F (x,v)*tubeGaussianChirp (tubeFresnelB Lφ) v
  have hLφ:Lφ≠0:=by
    unfold Lφ
    rcases tubeCriticalSign_cases positive flip with h|h <;> rw [h] <;> simp [hμ]
  have hlu:l≤u:=by dsimp [l,u];linarith
  have hφ:∀θ∈uIcc l u,HasDerivAt φ (J θ) θ:=by
    intro θ hθ
    rw [uIcc_of_le hlu] at hθ
    exact tubeCriticalAngleCoord_hasDerivAt hp hθ
  have hJ:ContinuousOn J (uIcc l u):=by
    rw [uIcc_of_le hlu]
    exact tubeCriticalAngleJac_continuousOn hp
  have hφord:φ l≤φ u:=
    (tubeCriticalAngleCoord_strictMono hp).monotoneOn ⟨le_rfl,hlu⟩ ⟨hlu,le_rfl⟩ hlu
  have hF:ContDiff ℝ ∞ F:=(tubeCriticalFixedMorseAmplitude_smooth_jet_le s ν hH).1
  have hG:Continuous G:=by
    unfold G tubeGaussianChirp
    exact ((hF.continuous.comp (by fun_prop)).mul (by fun_prop))
  have hKD:tubeCriticalParamSupport e χ D E Ω⊆tubeCriticalDomain e positive:=
    (tubeCriticalParamSupport_subset e χ D E Ω).trans hΩD
  have hG0 (v:ℝ) (hv:v∉Icc (φ l) (φ u)):G v=0:=by
    have hF0:F (x,v)=0:=by
      by_contra hn
      exact hv (tubeCriticalSliceSection s ν hKD x v (hS hn)).2
    unfold G
    rw [hF0,zero_mul]
  have hSub:=tube_complex_morse_change hφ hJ hG
  have hGint:(∫ w in φ l..φ u,G w)=∫ w:ℝ,G w:=by
    rw [intervalIntegral.integral_of_le hφord,←integral_Icc_eq_integral_Ioc]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hG0
  have heq:(∫ θ in l..u,
      Complex.exp (Complex.I*(μ:ℂ)*(tubeAngularPhase (tubeCriticalAmpParam p) ν θ:ℂ))*
      (tubeFixedDressedAmplitude high e L Q j χ ζ FreqMid D E (fun _=>1) σ q η g
        (tubeFreeEnergyAngle x.2.1 x.2.2 x.1 θ)*
        (tubeCriticalPartitionWeight flip (p,θ-c):ℂ)))=
      ∫ θ in l..u,A*((J θ:ℂ)*G (φ θ)):=by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le hlu] at hθ
    have hy:=tubeCritical_collar_inside hp hθ
    change c - 3/16 ≤ θ ∧ θ ≤ c + 3/16 at hθ
    have hθ':|θ-c|≤1/4:=abs_le.mpr ⟨by linarith only [hθ.1],by linarith only [hθ.2]⟩
    have hPhase:=tubeCriticalAngularPhase_factor (e:=e) (μ:=μ) (positive:=positive) flip hp hθ'
    have hAmp:=hId (p,θ-c) hy
    have hAttach:tubeCriticalSliceAttach s ν (x,φ θ)=
        tubeTriangular (tubeCriticalMorseCoord positive flip) (p,θ-c):=rfl
    have hFJ:F (x,φ θ)*(J θ:ℂ)=
        tubeFixedDressedAmplitude high e L Q j χ ζ FreqMid D E (fun _=>1) σ q η g
          (tubeFreeEnergyAngle x.2.1 x.2.2 x.1 θ)*
          (tubeCriticalPartitionWeight flip (p,θ-c):ℂ):=by
      unfold F tubeCriticalFixedMorseAmplitude
      rw [Function.comp_apply,hAttach]
      change H (tubeTriangular (tubeCriticalMorseCoord positive flip) (p,θ-c))*
        (tubeChartJacobian (tubeCriticalMorseCoord positive flip) (p,θ-c):ℂ)=_
      rw [hAmp]
      have hm:=tubeCriticalActualAmplitude_matches_fixed high flip e L Q j χ ζ FreqMid D E Ω
        σ q η g p (θ-c) (by rfl) hΩ
      rw [show tubeCriticalBranch flip p+(θ-c)=θ by dsimp [c]; ring] at hm
      exact hm
    change Complex.exp (Complex.I*(μ:ℂ)*(tubeAngularPhase (tubeCriticalAmpParam p) p.2.1 θ:ℂ))*_ = _
    rw [hPhase,←hFJ]
    change (A*tubeGaussianChirp (tubeFresnelB Lφ) (φ θ))*(F (x,φ θ)*(J θ:ℂ)) = _
    unfold G
    ring
  change (∫ θ in l..u,_) =_
  rw [heq,intervalIntegral.integral_const_mul,hSub,hGint]
  change A*tubeJointChirp F Lφ x=_
  rw [tube_fresnel_normalization_exact F hLφ x.2.1 x.1 x.2.2]

/-- Original larger closed collar used in the author's exact
periodic partition has zero branch weight outside radius 1/8,
including its endpoints. It can therefore be reduced to the closed
3/16 collar before applying the interior smooth inverse theorem. -/
theorem tubeCriticalPartitionWeight_closed_support {e:ℝ} {positive:Bool}
    (flip:Bool) {p:TubeCriticalParam} (hp:p∈tubeCriticalDomain e positive)
    {θ:ℝ} (hθ:θ∈Icc (tubeCriticalBranch flip p-1/4)
      (tubeCriticalBranch flip p+1/4))
    (hW:tubeCriticalPartitionWeight flip (p,θ-tubeCriticalBranch flip p)≠0):
    |θ-tubeCriticalBranch flip p|≤1/8:=by
  have hRatio:=hp.2.2.le
  obtain ⟨h0,hπ⟩:=tube_angular_critical_collars_in_shifted_dot hRatio
  have hShift:θ∈Icc (-(Real.pi/2)) (3*Real.pi/2):=by
    cases flip
    · exact ⟨h0.1.trans hθ.1,hθ.2.trans h0.2⟩
    · exact ⟨hπ.1.trans hθ.1,hθ.2.trans hπ.2⟩
  obtain ⟨hs0,hsπ⟩:=tube_angular_partition_critical_support_dot hRatio hShift
  have hCancel:tubeCriticalBranch flip p+(θ-tubeCriticalBranch flip p)=θ:=by ring
  unfold tubeCriticalPartitionWeight at hW
  rw [hCancel] at hW
  cases flip
  · exact hs0 hW
  · exact hsπ hW

theorem tube_critical_branch_integral_small_collar {e:ℝ} {positive:Bool} (flip:Bool)
    {p:TubeCriticalParam} (hp:p∈tubeCriticalDomain e positive)
    (F:ℝ→ℂ)
    (hF:ContinuousOn (fun θ=>F θ*(tubeCriticalPartitionWeight flip
      (p,θ-tubeCriticalBranch flip p):ℂ))
      (Icc (tubeCriticalBranch flip p-1/4) (tubeCriticalBranch flip p+1/4))):
    let c:=tubeCriticalBranch flip p
    let G:=fun θ=>F θ*(tubeCriticalPartitionWeight flip (p,θ-c):ℂ)
    (∫ θ in c-1/4..c+1/4,G θ)=∫ θ in c-3/16..c+3/16,G θ:=by
  intro c G
  have h₁:c-1/4≤c-3/16:=by linarith
  have h₂:c-3/16≤c+3/16:=by linarith
  have h₃:c+3/16≤c+1/4:=by linarith
  have hGL:IntervalIntegrable G volume (c-1/4) (c-3/16):=
    (hF.mono (Icc_subset_Icc le_rfl (h₂.trans h₃))).intervalIntegrable_of_Icc h₁
  have hGM:IntervalIntegrable G volume (c-3/16) (c+3/16):=
    (hF.mono (Icc_subset_Icc h₁ h₃)).intervalIntegrable_of_Icc h₂
  have hGR:IntervalIntegrable G volume (c+3/16) (c+1/4):=
    (hF.mono (Icc_subset_Icc (h₁.trans h₂) le_rfl)).intervalIntegrable_of_Icc h₃
  have hLeft:(∫ θ in c-1/4..c-3/16,G θ)=0:=by
    calc
      _=∫ θ in c-1/4..c-3/16,(0:ℂ):=by
        apply intervalIntegral.integral_congr
        intro θ hθ
        rw [uIcc_of_le h₁] at hθ
        have hBig:θ∈Icc (c-1/4) (c+1/4):=⟨hθ.1,hθ.2.trans (h₂.trans h₃)⟩
        have hW:tubeCriticalPartitionWeight flip (p,θ-c)=0:=by
          by_contra h
          have hB:=tubeCriticalPartitionWeight_closed_support flip hp hBig h
          linarith [(abs_le.mp hB).1,hθ.2]
        simp [G,hW]
      _=0:=by simp
  have hRight:(∫ θ in c+3/16..c+1/4,G θ)=0:=by
    calc
      _=∫ θ in c+3/16..c+1/4,(0:ℂ):=by
        apply intervalIntegral.integral_congr
        intro θ hθ
        rw [uIcc_of_le h₃] at hθ
        have hBig:θ∈Icc (c-1/4) (c+1/4):=⟨(h₁.trans (h₂.trans hθ.1)),hθ.2⟩
        have hW:tubeCriticalPartitionWeight flip (p,θ-c)=0:=by
          by_contra h
          have hB:=tubeCriticalPartitionWeight_closed_support flip hp hBig h
          linarith [(abs_le.mp hB).2,hθ.1]
        simp [G,hW]
      _=0:=by simp
  have hLM:=intervalIntegral.integral_add_adjacent_intervals hGL hGM
  have hLMR:=intervalIntegral.integral_add_adjacent_intervals (hGL.trans hGM) hGR
  rw [hLeft,zero_add] at hLM
  rw [←hLM,hRight,add_zero] at hLMR
  exact hLMR.symm

#print axioms tube_complex_morse_change
#print axioms tubeCriticalAngularPhase_factor
#print axioms tube_actual_critical_angular_integral
#print axioms tubeCriticalPartitionWeight_closed_support
#print axioms tube_critical_branch_integral_small_collar
end Wigner.Opposing.Tube
