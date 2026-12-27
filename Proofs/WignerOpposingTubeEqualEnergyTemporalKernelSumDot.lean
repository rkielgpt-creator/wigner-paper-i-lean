module
public import WignerOpposingTubeEqualEnergyTemporalContinuityDot
@[expose] public section

/-! Exact literal temporal kernel sum at a single harmonic and a
single signed g in the small angular regime. The three angular
integrals are genuine continuous functions of z on the time band,
so their sum can be integrated without totalized-integral mistakes.
The critical indices are the same physical scales as the small
rest, with only the branch bit different. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff Flandrin.OpposingTemporal.Stationary
open scoped ContDiff Interval Topology
attribute [local instance] Measure.Subtype.measureSpace

def tubeCriticalIndexOfSmall {high:Bool} {ηmax gmin G νmax rmax hmax:ℝ}
    (i:TubeNonstatPhysicalIndex high false ηmax gmin G νmax rmax)
    (hgmin:0<gmin) (hG:0≤G) (hscale:i.q*i.η≤hmax) (flip:Bool):
    TubeCriticalTemporalIndex (ηmax*G) gmin G νmax hmax where
  R:=i.R
  q:=i.q
  η:=i.η
  g:=i.g
  n:=i.n
  flip:=flip
  hR:=i.hR
  hq:=i.hq
  hη:=i.hη
  hRet:=i.hRet
  hγ:=tubeNonstatTemporalDetuning_bound hG i
  hg:=tubeNonstatActualSignedG_mem i hgmin
  hν:=⟨div_nonneg (Nat.cast_nonneg _) (by
    have hμ:0<tubeNonstatMu i:=lt_of_lt_of_le (sq_pos_of_pos (zero_lt_one.trans_le i.hq)) (tubeNonstatMu_ge_square i)
    exact hμ.le),i.hν rfl⟩
  hsmall:=hscale

theorem tube_original_three_angular_sum
    {z₀ z₁ «λ»:ℝ} (Θ:ℝ→ℝ→ℝ→ℝ) (H H0 Hπ Hr:ℝ→ℝ→ℝ→ℂ) (t w:ℝ)
    (hEq:∀z,H z w t=H0 z w t+Hπ z w t+Hr z w t)
    (hI0:IntervalIntegrable (fun z=>H0 z w t*wave («λ»*Θ z w t)) volume z₀ z₁)
    (hIπ:IntervalIntegrable (fun z=>Hπ z w t*wave («λ»*Θ z w t)) volume z₀ z₁)
    (hIr:IntervalIntegrable (fun z=>Hr z w t*wave («λ»*Θ z w t)) volume z₀ z₁):
    original z₀ z₁ «λ» 1 Θ H t w=
      original z₀ z₁ «λ» 1 Θ H0 t w+original z₀ z₁ «λ» 1 Θ Hπ t w+
      original z₀ z₁ «λ» 1 Θ Hr t w:=by
  unfold original
  rw [mul_one]
  have he:(∫ z in z₀..z₁,H z w t*wave («λ»*Θ z w t))=
      ∫ z in z₀..z₁,(H0 z w t*wave («λ»*Θ z w t)+Hπ z w t*wave («λ»*Θ z w t))+
        Hr z w t*wave («λ»*Θ z w t):=by
    apply intervalIntegral.integral_congr
    intro z _
    dsimp only
    rw [hEq,add_mul,add_mul]
  rw [he,intervalIntegral.integral_add (hI0.add hIπ) hIr,intervalIntegral.integral_add hI0 hIπ]
  ring

theorem tube_equal_energy_large_kernel_exact
    (high:Bool) (e L Q:ℝ) (j:ℕ) (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ)
    (z₀ z₁:ℝ) {ηmax gmin G νmax rmax:ℝ}
    (i:TubeNonstatPhysicalIndex high true ηmax gmin G νmax rmax):
    tubeEqualEnergyFullRawKernel high e L Q j χ ζ FreqMid D E z₀ z₁ i.R i.q i.η i.g i.n=
      tubeNonstatRawTemporalKernel high true e L Q j χ ζ FreqMid D E z₀ z₁ i:=by
  funext t w
  unfold tubeEqualEnergyFullRawKernel tubeNonstatRawTemporalKernel original
  apply congrArg (((i.R*i.q*1:ℝ):ℂ)*·)
  apply intervalIntegral.integral_congr
  intro z _
  dsimp only
  rw [tube_equal_energy_large_angular_exact high e L Q j χ ζ FreqMid D E i z w t] <;> rfl

theorem tube_equal_energy_small_kernel_exact
    (high:Bool) (e L Q:ℝ) (j:ℕ) (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ)
    {ηmax gmin G νmax rmax hmax a b c d z₀ z₁:ℝ}
    (i:TubeNonstatPhysicalIndex high false ηmax gmin G νmax rmax)
    (hgmin:0<gmin) (hG:0≤G) (hscale:i.q*i.η≤hmax) (ha:0<a) (hc:0<c)
    (hνmax:νmax<gmin*min a c/4) (hz:z₀≤z₁)
    (hES:tsupport E⊆Icc c d×ˢ Icc a b)
    (hα:ContinuousOn (fun z=>highA (shearB e) ((1/i.q,i.η*i.g),z)) (Icc z₀ z₁))
    (hγ:ContinuousOn (fun z=>highC (shearB e) ((1/i.q,i.η*i.g),z)) (Icc z₀ z₁))
    (hBase:Continuous (tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/i.R) i.q i.η i.g))
    (t:ℝ) (w:Icc a b):
    let i0:=tubeCriticalIndexOfSmall i hgmin hG hscale false
    let iπ:=tubeCriticalIndexOfSmall i hgmin hG hscale true
    tubeEqualEnergyFullRawKernel high e L Q j χ ζ FreqMid D E z₀ z₁ i.R i.q i.η i.g i.n t w=
      tubeCriticalRawTemporalKernel high e L Q j χ ζ FreqMid D E z₀ z₁ i0 t w+
      tubeCriticalRawTemporalKernel high e L Q j χ ζ FreqMid D E z₀ z₁ iπ t w+
      tubeNonstatRawTemporalKernel high false e L Q j χ ζ FreqMid D E z₀ z₁ i t w:=by
  intro i0 iπ
  by_cases ht:t∈Icc c d
  · have hg:i.g≠0:=abs_pos.mp (hgmin.trans_le i.hgmin)
    have ht0:0<t:=hc.trans_le ht.1
    let H0:=tubeCriticalRawBranchAmplitude high false e L Q j χ ζ FreqMid D E
      (1/i.R) i.q i.η i.g (tubeNonstatMu i) ((i.n:ℝ)/tubeNonstatMu i)
    let Hπ:=tubeCriticalRawBranchAmplitude high true e L Q j χ ζ FreqMid D E
      (1/i.R) i.q i.η i.g (tubeNonstatMu i) ((i.n:ℝ)/tubeNonstatMu i)
    let Hr:=tubeNonstatRawTemporalAmplitude high false e L Q j χ ζ FreqMid D E i
    let H:=tubeEqualEnergyFullAngular high e L Q j χ ζ FreqMid D E i.R i.q i.η i.g i.n
    let Θ:=tubeEqualEnergyZeroPhase (shearB e) i.q i.η i.g
    have hW:ContinuousOn (fun z=>wave ((i.R*i.q)*Θ z w t)) (Icc z₀ z₁):=by
      have hP:ContinuousOn (fun z=>Θ z w t) (Icc z₀ z₁):=by
        unfold Θ tubeEqualEnergyZeroPhase temporalPhase
        exact ((continuous_id.continuousOn.sub (hα.mul continuousOn_const)).sub
          ((hγ.mul continuousOn_const).mul continuousOn_const)).add continuousOn_const
      exact wave_continuous.comp_continuousOn (continuousOn_const.mul hP)
    have hw : Continuous (fun z : ℝ => (z,w)) := continuous_id.prodMk continuous_const
    have hA0 :=
      (tube_actual_critical_angular_continuous_input high false e L Q j χ ζ FreqMid D E
        (1/i.R) i.q i.η i.g (tubeNonstatMu i) ((i.n:ℝ)/tubeNonstatMu i)
        (b:=b) ha ht0 hg hBase).comp hw
    have hAπ :=
      (tube_actual_critical_angular_continuous_input high true e L Q j χ ζ FreqMid D E
        (1/i.R) i.q i.η i.g (tubeNonstatMu i) ((i.n:ℝ)/tubeNonstatMu i)
        (b:=b) ha ht0 hg hBase).comp hw
    have hAr :=
      (tube_actual_nonstat_angular_continuous_input high false e L Q j χ ζ FreqMid D E i
        (b:=b) ha ht0 hg hBase).comp hw
    dsimp only [Function.comp_def] at hA0 hAπ hAr
    have hI0:IntervalIntegrable (fun z=>H0 z w t*wave ((i.R*i.q)*Θ z w t)) volume z₀ z₁:=
      (hA0.continuousOn.mul hW).intervalIntegrable_of_Icc hz
    have hIπ:IntervalIntegrable (fun z=>Hπ z w t*wave ((i.R*i.q)*Θ z w t)) volume z₀ z₁:=
      (hAπ.continuousOn.mul hW).intervalIntegrable_of_Icc hz
    have hIr:IntervalIntegrable (fun z=>Hr z w t*wave ((i.R*i.q)*Θ z w t)) volume z₀ z₁:=
      (hAr.continuousOn.mul hW).intervalIntegrable_of_Icc hz
    have hEq(z:ℝ):H z w t=H0 z w t+Hπ z w t+Hr z w t:=
      tube_equal_energy_small_angular_exact high e L Q j χ ζ FreqMid D E hgmin ha hc hνmax hES i hBase z w t
    exact tube_original_three_angular_sum Θ H H0 Hπ Hr t w hEq hI0 hIπ hIr
  · rw [tubeEqualEnergyFullRawKernel_zero_output high e L Q j χ ζ FreqMid D E z₀ z₁ i.R i.q i.η i.g i.n hES ht,
      tubeCriticalRawTemporalKernel_zero_output high e L Q j χ ζ FreqMid D E z₀ z₁ i0 hES ht,
      tubeCriticalRawTemporalKernel_zero_output high e L Q j χ ζ FreqMid D E z₀ z₁ iπ hES ht,
      tubeNonstatRawTemporalKernel_zero_output high false e L Q j χ ζ FreqMid D E z₀ z₁ i hES ht]
    norm_num

#print axioms tube_original_three_angular_sum
#print axioms tube_equal_energy_large_kernel_exact
#print axioms tube_equal_energy_small_kernel_exact
end Wigner.Opposing.Tube
