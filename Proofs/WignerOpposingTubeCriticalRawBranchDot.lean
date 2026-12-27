module
public import WignerOpposingTubeCriticalFixedOmegaDot
public import WignerOpposingTubeNonstatActualFamilyDot
@[expose] public section

/-! The actual raw branch angular integrals equal their normalized
Fresnel chart amplitudes globally on real free coordinates. Inside
the actual D/E support Ω is one; outside it both the physical base
and the transported chart are zero. Thus no auxiliary chart cutoff
has changed the operator. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory
open Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology

def tubeCriticalRawBranchAmplitude (high flip:Bool) (e L Q:ℝ) (j:ℕ) (χ:ℝ→ℂ)
    (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) (σ q η g μ ν:ℝ) (z w t:ℝ):ℂ:=
  let p:=tubeCriticalPacketParam (tubeFixedScale σ q η g) ν (w,(z,t))
  let c:=tubeCriticalBranch flip p
  ∫ θ in c-1/4..c+1/4,
    wave (μ*tubeAngularPhase (tubeCriticalAmpParam p) ν θ)*
      tubeNonstatBase high e L Q j χ ζ FreqMid D E σ q η g ((w,(z,t)),θ)*
      (tubeCriticalPartitionWeight flip (p,θ-c):ℂ)

theorem tubeCriticalBranch_mask_continuous (flip:Bool) (p:TubeCriticalParam):
    Continuous (fun θ:ℝ=>tubeCriticalPartitionWeight flip
      (p,θ-tubeCriticalBranch flip p)):=by
  let A:=tubeCriticalAmpParam p
  let ν:=p.2.1
  let c0:=tubeAngularCritical0 A ν
  let cπ:=tubeAngularCriticalPi A ν
  have h0:Continuous (tubeAngularMask0Dot A ν):=
    (tube_angular_patch_smooth_dot.comp
      (show ContDiff ℝ ∞ (fun θ:ℝ=>(c0,θ)) by fun_prop)).continuous
  have hp:Continuous (tubeAngularPatchDot cπ):=
    (tube_angular_patch_smooth_dot.comp
      (show ContDiff ℝ ∞ (fun θ:ℝ=>(cπ,θ)) by fun_prop)).continuous
  have hπ:Continuous (tubeAngularMaskPiDot A ν):=by
    unfold tubeAngularMaskPiDot
    exact (continuous_const.sub h0).mul hp
  have he:(fun θ:ℝ=>tubeCriticalPartitionWeight flip (p,θ-tubeCriticalBranch flip p))=
      if flip then tubeAngularMaskPiDot A ν else tubeAngularMask0Dot A ν:=by
    funext θ
    unfold tubeCriticalPartitionWeight
    rw [show tubeCriticalBranch flip p+(θ-tubeCriticalBranch flip p)=θ by ring]
    cases flip <;> rfl
  rw [he]
  cases flip
  · exact h0
  · exact hπ

theorem tubeCriticalRawBranch_exact
    (high flip positive:Bool) (e L Q:ℝ) (j:ℕ) (χ:ℝ→ℂ)
    (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) (Ω:TubeCriticalParam→ℝ)
    {σ q η g μ ν:ℝ} (hμ:0<μ)
    (hBase:Continuous (tubeNonstatBase high e L Q j χ ζ FreqMid D E σ q η g))
    {z₀ z₁ a b c d:ℝ} (hz:0<z₀) (ha:0<a) (hc:0<c)
    (hDS:tsupport D⊆Icc z₀ z₁×ˢ univ) (hES:tsupport E⊆Icc c d×ˢ Icc a b)
    (hΩD:tsupport Ω⊆tubeCriticalDomain e positive)
    (hChart:∀x:TubePacketCoord,(x,0) ∈ tubeNonstatDESupport g D E→
      tubeCriticalPacketParam (tubeFixedScale σ q η g) ν x∈tubeCriticalDomain e positive)
    (hΩ:∀x:TubePacketCoord,(x,0) ∈ tubeNonstatDESupport g D E→
      Ω (tubeCriticalPacketParam (tubeFixedScale σ q η g) ν x)=1)
    (H:TubeCriticalParam×ℝ→ℂ) (hH:ContDiff ℝ ∞ H)
    (hS:Function.support H⊆tubeTriangular (tubeCriticalMorseCoord positive flip) ''
      (tubeCriticalParamSupport e χ D E Ω×ˢ Icc (-(1/8:ℝ)) (1/8)))
    (hId:∀y∈tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4),
      H (tubeTriangular (tubeCriticalMorseCoord positive flip) y)*
        (tubeChartJacobian (tubeCriticalMorseCoord positive flip) y:ℂ)=
      tubeCriticalActualAmplitude high flip e L Q j q χ ζ FreqMid D E Ω y)
    (z w t:ℝ):
    let p:=tubeCriticalPacketParam (tubeFixedScale σ q η g) ν (w,(z,t))
    let Lφ:=tubeCriticalSign positive flip*μ
    tubeCriticalRawBranchAmplitude high flip e L Q j χ ζ FreqMid D E σ q η g μ ν z w t=
      (Real.sqrt μ)⁻¹ •
        (wave (μ*tubeAngularPhase (tubeCriticalAmpParam p) ν (tubeCriticalBranch flip p))*
          tubeFresnelNormalizedAmplitude
            (tubeCriticalFixedMorseAmplitude (tubeFixedScale σ q η g) ν H) Lφ z w t):=by
  intro p Lφ
  let x:TubePacketCoord:=(w,(z,t))
  let s:=tubeFixedScale σ q η g
  let F:=tubeCriticalFixedMorseAmplitude s ν H
  let M:=tubeFresnelNormalizedAmplitude F Lφ
  let c₀:=tubeCriticalBranch flip p
  let B:=tubeNonstatBase high e L Q j χ ζ FreqMid D E σ q η g
  let W:=fun θ:ℝ=>wave (μ*tubeAngularPhase (tubeCriticalAmpParam p) ν θ)
  let G:=fun θ:ℝ=>W θ*B (x,θ)
  have hw:Continuous W:=by
    unfold W wave tubeAngularPhase
    fun_prop
  have hG:Continuous G:=hw.mul (hBase.comp (by fun_prop))
  by_cases hx:(x,0) ∈ tubeNonstatDESupport g D E
  · have hp:=hChart x hx
    have hΩp:=hΩ x hx
    have hcG:Continuous (fun θ:ℝ=>G θ*(tubeCriticalPartitionWeight flip (p,θ-c₀):ℂ)):=
      hG.mul (Complex.ofRealCLM.continuous.comp (tubeCriticalBranch_mask_continuous flip p))
    have hsmall:=tube_critical_branch_integral_small_collar flip hp G hcG.continuousOn
    have hBraw(θ:ℝ):B (x,θ)=
        tubeFixedDressedAmplitude high e L Q j χ ζ FreqMid D E (fun _=>1)
          σ q η g (tubeFreeEnergyAngle z t w θ):=by
      have hθ:(x,θ) ∈ tubeNonstatDESupport g D E:=hx
      have hpos:=tubeNonstatDESupport_positive hz ha hc hDS hES hθ
      simp [B,tubeNonstatBase,hpos,tubeNonstatRaw,tubeNonstatFreeIso,x]
    have hWave(θ:ℝ):W θ=
        Complex.exp (Complex.I*(μ:ℂ)*(tubeAngularPhase (tubeCriticalAmpParam p) ν θ:ℂ)):=by
      unfold W wave
      congr 1
      push_cast
      ring
    have hsmallExact:
        (∫ θ in c₀-3/16..c₀+3/16,G θ*(tubeCriticalPartitionWeight flip (p,θ-c₀):ℂ))=
        Complex.exp (Complex.I*(μ:ℂ)*(tubeAngularPhase (tubeCriticalAmpParam p) ν c₀:ℂ))*
          ((Real.sqrt |Lφ|)⁻¹ • M z w t):=by
      have h:=tube_actual_critical_angular_integral high flip positive e L Q j χ ζ FreqMid D E Ω
        hμ.ne' x H hH hΩD hS hId hp hΩp
      dsimp only at h
      change (∫ θ in c₀-3/16..c₀+3/16,_) =_
      rw [←h]
      apply intervalIntegral.integral_congr
      intro θ _
      dsimp only [G]
      rw [hBraw,hWave,mul_assoc]
    have hAbs:|Lφ|=μ:=by
      dsimp [Lφ]
      rcases tubeCriticalSign_cases positive flip with h|h <;>
        rw [h,abs_mul,abs_of_pos hμ] <;> norm_num
    change (∫ θ in c₀-1/4..c₀+1/4,G θ*(tubeCriticalPartitionWeight flip (p,θ-c₀):ℂ))=_
    rw [hsmall,hsmallExact,hAbs,←hWave c₀,Complex.real_smul,Complex.real_smul]
    ring
  · have hB0(θ:ℝ):B (x,θ)=0:=by
      by_contra hn
      have hSupp:=tubeNonstatBase_tsupport high e L Q j χ ζ FreqMid D E σ q η g
        (subset_tsupport _ hn)
      exact hx hSupp
    have hKD:tubeCriticalParamSupport e χ D E Ω⊆tubeCriticalDomain e positive:=
      (tubeCriticalParamSupport_subset e χ D E Ω).trans hΩD
    have hF0(v:ℝ):F (x,v)=0:=by
      by_contra hn
      have hP: p∈tubeCriticalParamSupport e χ D E Ω:=
        (tubeCriticalSliceSection s ν hKD x v (hS hn)).1
      have hTime:tubeCriticalTimeDetune p∈tsupport D:=hP.1.1.2
      have hEnergy:tubeCriticalEnergy p∈tsupport E:=hP.1.2
      apply hx
      exact ⟨hTime,hEnergy⟩
    have hM0:M z w t=0:=by
      unfold M tubeFresnelNormalizedAmplitude tubeJointChirp
      dsimp only [x] at hF0
      simp [hF0]
    change (∫ θ in c₀-1/4..c₀+1/4,G θ*(tubeCriticalPartitionWeight flip (p,θ-c₀):ℂ))=_
    have hG0(θ:ℝ):G θ*(tubeCriticalPartitionWeight flip (p,θ-c₀):ℂ)=0:=by simp [G,hB0]
    dsimp only [M,F,s] at hM0
    simp [hG0,hM0]

#print axioms tubeCriticalBranch_mask_continuous
#print axioms tubeCriticalRawBranch_exact
end Wigner.Opposing.Tube
