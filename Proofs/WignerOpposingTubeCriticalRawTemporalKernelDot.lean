module
public import WignerOpposingTubeCriticalRawBranchDot
public import WignerOpposingTubeActualCriticalTemporalUnitDot
@[expose] public section

/-! Restore the actual critical phase in the temporal operator,
and the μ^-1/2 from the angular Fresnel change exactly once.
The temporal scale is λ=Rq, the phase multiplier is qη and
λ(qη)=μ=Rq²η. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open Flandrin.OpposingTemporal.Stationary Flandrin.OpposingTemporal.Stationary.Local
open scoped ContDiff Interval Topology
attribute [local instance] Measure.Subtype.measureSpace

def tubeCriticalPhysicalMu {δ g₀ G νmax hmax:ℝ}
    (i:TubeCriticalTemporalIndex δ g₀ G νmax hmax):ℝ:=i.R*i.q^2*i.η

def tubeCriticalZeroPhase (b:ℝ) {δ g₀ G νmax hmax:ℝ}
    (i:TubeCriticalTemporalIndex δ g₀ G νmax hmax):ℝ→ℝ→ℝ→ℝ:=
  temporalPhase (tubeCriticalTemporalAlpha b i) (tubeCriticalTemporalGamma b i) (fun _ _=>0) 1

def tubeCriticalFullPhase (b:ℝ) {δ g₀ G νmax hmax:ℝ}
    (i:TubeCriticalTemporalIndex δ g₀ G νmax hmax):ℝ→ℝ→ℝ→ℝ:=
  temporalPhase (tubeCriticalTemporalAlpha b i) (tubeCriticalTemporalGamma b i)
    (tubeCriticalTemporalField i) 1

def tubeCriticalPhysicalParam {δ g₀ G νmax hmax:ℝ}
    (i:TubeCriticalTemporalIndex δ g₀ G νmax hmax) (x:TubePacketCoord):TubeCriticalParam:=
  tubeCriticalPacketParam (tubeFixedScale (1/i.R) i.q i.η i.g) (tubeCriticalTemporalNu i) x

theorem tubeCriticalPhysicalMu_pos {δ g₀ G νmax hmax:ℝ}
    (i:TubeCriticalTemporalIndex δ g₀ G νmax hmax):0<tubeCriticalPhysicalMu i:=by
  have hR:=zero_lt_one.trans_le i.hR
  have hq:=zero_lt_one.trans_le i.hq
  have hη:=i.hη
  unfold tubeCriticalPhysicalMu
  positivity

theorem tubeCriticalField_phase_exact {δ g₀ G νmax hmax:ℝ}
    (i:TubeCriticalTemporalIndex δ g₀ G νmax hmax) (z w t:ℝ):
    let p:=tubeCriticalPhysicalParam i (w,(z,t))
    (i.R*i.q)*tubeCriticalTemporalField i t w=
      tubeCriticalPhysicalMu i*tubeAngularPhase (tubeCriticalAmpParam p) (tubeCriticalTemporalNu i)
        (tubeCriticalBranch i.flip p):=by
  intro p
  have hValue:tubeAngularFieldCriticalValue i.flip ((i.g,tubeCriticalTemporalNu i),(t,w))=
      tubeAngularPhase (tubeCriticalAmpParam p) (tubeCriticalTemporalNu i) (tubeCriticalBranch i.flip p):=by
    unfold tubeAngularFieldCriticalValue tubeAngularFieldCriticalAngle tubeAngularFieldA tubeCriticalBranch
      tubeCriticalAmpParam p tubeCriticalPhysicalParam tubeCriticalPacketParam
    cases i.flip <;> rfl
  unfold tubeCriticalTemporalField tubeTemporalCriticalPhase
  rw [hValue,←mul_assoc,tubeCriticalTemporalScale_exact]
  rfl

theorem tubeCriticalTemporalWave_exact (b:ℝ) {δ g₀ G νmax hmax:ℝ}
    (i:TubeCriticalTemporalIndex δ g₀ G νmax hmax) (z w t:ℝ):
    let p:=tubeCriticalPhysicalParam i (w,(z,t))
    wave (tubeCriticalPhysicalMu i*tubeAngularPhase (tubeCriticalAmpParam p)
      (tubeCriticalTemporalNu i) (tubeCriticalBranch i.flip p))*
      wave ((i.R*i.q)*tubeCriticalZeroPhase b i z w t)=
    wave ((i.R*i.q)*tubeCriticalFullPhase b i z w t):=by
  intro p
  rw [←tubeCriticalField_phase_exact i z w t]
  unfold wave
  rw [←Complex.exp_add]
  congr 1
  unfold tubeCriticalFullPhase tubeCriticalZeroPhase temporalPhase
  push_cast
  ring

def tubeCriticalRawTemporalKernel (high:Bool) (e L Q:ℝ) (j:ℕ) (χ:ℝ→ℂ)
    (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) (z₀ z₁:ℝ)
    {δ g₀ G νmax hmax:ℝ} (i:TubeCriticalTemporalIndex δ g₀ G νmax hmax):ℝ→ℝ→ℂ:=
  original z₀ z₁ (i.R*i.q) 1 (tubeCriticalZeroPhase (shearB e) i)
    (tubeCriticalRawBranchAmplitude high i.flip e L Q j χ ζ FreqMid D E
      (1/i.R) i.q i.η i.g (tubeCriticalPhysicalMu i) (tubeCriticalTemporalNu i))

/-- Exact temporal kernel equality after the already-established
global branch identity. This algebra connector does not assume a
bound, and its input equality is supplied by the actual chart. -/
theorem tubeCriticalRawTemporalKernel_exact
    (high:Bool) (e L Q:ℝ) (j:ℕ) (χ:ℝ→ℂ)
    (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) (z₀ z₁:ℝ)
    {δ g₀ G νmax hmax:ℝ} (i:TubeCriticalTemporalIndex δ g₀ G νmax hmax)
    (H:ℝ→ℝ→ℝ→ℂ)
    (hEq:∀z w t,
      let p:=tubeCriticalPhysicalParam i (w,(z,t))
      tubeCriticalRawBranchAmplitude high i.flip e L Q j χ ζ FreqMid D E
        (1/i.R) i.q i.η i.g (tubeCriticalPhysicalMu i) (tubeCriticalTemporalNu i) z w t=
        (Real.sqrt (tubeCriticalPhysicalMu i))⁻¹ •
          (wave (tubeCriticalPhysicalMu i*tubeAngularPhase (tubeCriticalAmpParam p)
            (tubeCriticalTemporalNu i) (tubeCriticalBranch i.flip p))*H z w t))
    (t w:ℝ):
    tubeCriticalRawTemporalKernel high e L Q j χ ζ FreqMid D E z₀ z₁ i t w=
      (( (Real.sqrt (tubeCriticalPhysicalMu i))⁻¹:ℝ):ℂ)*
        original z₀ z₁ (i.R*i.q) 1 (tubeCriticalFullPhase (shearB e) i) H t w:=by
  let s:=(( (Real.sqrt (tubeCriticalPhysicalMu i))⁻¹:ℝ):ℂ)
  unfold tubeCriticalRawTemporalKernel original
  have he:(fun z:ℝ=>tubeCriticalRawBranchAmplitude high i.flip e L Q j χ ζ FreqMid D E
      (1/i.R) i.q i.η i.g (tubeCriticalPhysicalMu i) (tubeCriticalTemporalNu i) z w t*
      wave ((i.R*i.q)*tubeCriticalZeroPhase (shearB e) i z w t))=
      (fun z:ℝ=>s*(H z w t*wave ((i.R*i.q)*tubeCriticalFullPhase (shearB e) i z w t))):=by
    funext z
    rw [hEq,Complex.real_smul,←tubeCriticalTemporalWave_exact (shearB e) i z w t]
    ring
  rw [he,intervalIntegral.integral_const_mul]
  ring

#print axioms tubeCriticalPhysicalMu_pos
#print axioms tubeCriticalField_phase_exact
#print axioms tubeCriticalTemporalWave_exact
#print axioms tubeCriticalRawTemporalKernel_exact
end Wigner.Opposing.Tube
