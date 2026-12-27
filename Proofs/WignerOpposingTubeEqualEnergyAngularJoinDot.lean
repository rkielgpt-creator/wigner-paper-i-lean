module
public import WignerOpposingTubeCriticalTemporalActualBoundsDot
public import WignerOpposingTubeActualSignedBandScalarDot
@[expose] public section

/-! The literal equal-energy fixed-l angular kernel before estimating
any angular sector. Split its actual small-index circle into the two
critical collars and the exact periodic remainder; for large index
the entire circle is the nonstationary branch. No angular supremum
or detuning sum has yet been taken. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff Flandrin.OpposingTemporal.Stationary
open scoped ContDiff Interval Topology
attribute [local instance] Measure.Subtype.measureSpace

def tubeEqualEnergyZeroPhase (b q η g:ℝ):ℝ→ℝ→ℝ→ℝ:=
  temporalPhase (fun z=>highA b ((1/q,η*g),z)) (fun z=>highC b ((1/q,η*g),z))
    (fun _ _=>0) 1

def tubeEqualEnergyFullAngular (high:Bool) (e L Q:ℝ) (j:ℕ) (χ:ℝ→ℂ)
    (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) (R q η g:ℝ) (n:ℕ) (z w t:ℝ):ℂ:=
  ∫ θ in 0..2*Real.pi,
    tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/R) q η g ((w,(z,t)),θ)*
    wave (R*q^2*η*g*Real.sqrt t*Real.sqrt w*Real.cos θ-(n:ℝ)*θ)

def tubeEqualEnergyFullRawKernel (high:Bool) (e L Q:ℝ) (j:ℕ) (χ:ℝ→ℂ)
    (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) (z₀ z₁ R q η g:ℝ) (n:ℕ):ℝ→ℝ→ℂ:=
  original z₀ z₁ (R*q) 1 (tubeEqualEnergyZeroPhase (shearB e) q η g)
    (tubeEqualEnergyFullAngular high e L Q j χ ζ FreqMid D E R q η g n)

/-- No Fubini is needed for this connector: both literal kernels
integrate z after θ. The author interval integral equals the same
Lebesgue comap integral in the fixed-g scalar consumer. -/
theorem tube_equal_energy_fixedg_raw_kernel_eq
    (high:Bool) (e L Q:ℝ) (j l:ℕ) (χ:ℝ→ℂ)
    (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) {z₀ z₁:ℝ} (hz:z₀≤z₁)
    (R q η g U V:ℝ):
    tubeHighFixedGPacketValueDot (tubeEnergyMeasure z₀ z₁) (tubeBandZCoordDot z₀ z₁)
      high e L Q j l χ ζ FreqMid D E R q η g V U=
      tubeEqualEnergyFullRawKernel high e L Q j χ ζ FreqMid D E z₀ z₁ R q η g (l+1) U V:=by
  unfold tubeHighFixedGPacketValueDot tubeEqualEnergyFullRawKernel original
  rw [mul_one]
  apply congrArg ((↑(R*q):ℂ)*·)
  simp only [tubeBandZCoordDot,ContinuousMap.coe_mk]
  rw [tubeEnergyMeasure,integral_subtype_comap (μ:=volume) (s:=Icc z₀ z₁) measurableSet_Icc
    (fun z : ℝ => ∫ θ in (0:ℝ)..2*Real.pi,
      tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/R) q η g ((V,(z,U)),θ)*
        Complex.exp (((R*q*tubeHighOscPhase (shearB e) q η g z U V θ-((l+1:ℕ):ℝ)*θ:ℝ):ℂ)*Complex.I)),
    intervalIntegral.integral_of_le hz,←integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro z _
  dsimp only [tubeEqualEnergyFullAngular]
  rw [←intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro θ _
  have hphase:
      (R*q)*tubeHighOscPhase (shearB e) q η g z U V θ-((l+1:ℕ):ℝ)*θ=
      (R*q^2*η*g*Real.sqrt U*Real.sqrt V*Real.cos θ-((l+1:ℕ):ℝ)*θ)+
        (R*q)*tubeEqualEnergyZeroPhase (shearB e) q η g z V U:=by
    unfold tubeHighOscPhase tubeEqualEnergyZeroPhase temporalPhase
    ring
  change tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/R) q η g ((V,(z,U)),θ)*
      wave ((R*q)*tubeHighOscPhase (shearB e) q η g z U V θ-((l+1:ℕ):ℝ)*θ)=_
  rw [hphase,wave_add]
  dsimp only
  ring

theorem tube_equal_energy_large_angular_exact
    (high:Bool) (e L Q:ℝ) (j:ℕ) (χ:ℝ→ℂ)
    (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ)
    {ηmax gmin G νmax rmax:ℝ}
    (i:TubeNonstatPhysicalIndex high true ηmax gmin G νmax rmax) (z w t:ℝ):
    tubeEqualEnergyFullAngular high e L Q j χ ζ FreqMid D E i.R i.q i.η i.g i.n z w t=
      tubeNonstatRawTemporalAmplitude high true e L Q j χ ζ FreqMid D E i z w t:=by
  unfold tubeEqualEnergyFullAngular tubeNonstatRawTemporalAmplitude
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [tubeNonstatPhysicalAngularPoint,if_true,Complex.ofReal_one,mul_one,tubeNonstatMu,wave]
  congr 1
  congr 1
  push_cast
  ring

set_option maxHeartbeats 700000 in
/-- For small index use the true exact signed critical roots. On any
nonzero base D/E support the positive energy lower bound gives
|ν/A|<1/4. Off it every actual summand is zero, so the equality holds
globally on the free variables without a false positive-root claim. -/
theorem tube_equal_energy_small_angular_exact
    (high:Bool) (e L Q:ℝ) (j:ℕ) (χ:ℝ→ℂ)
    (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ)
    {ηmax gmin G νmax rmax a b c d:ℝ}
    (hgmin:0<gmin) (ha:0<a) (hc:0<c) (hνmax:νmax<gmin*min a c/4)
    (hES:tsupport E⊆Icc c d×ˢ Icc a b)
    (i:TubeNonstatPhysicalIndex high false ηmax gmin G νmax rmax)
    (hBase:Continuous (tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/i.R) i.q i.η i.g))
    (z w t:ℝ):
    let μ:=tubeNonstatMu i
    let ν:ℝ:=(i.n:ℝ)/μ
    tubeEqualEnergyFullAngular high e L Q j χ ζ FreqMid D E i.R i.q i.η i.g i.n z w t=
      tubeCriticalRawBranchAmplitude high false e L Q j χ ζ FreqMid D E
        (1/i.R) i.q i.η i.g μ ν z w t+
      tubeCriticalRawBranchAmplitude high true e L Q j χ ζ FreqMid D E
        (1/i.R) i.q i.η i.g μ ν z w t+
      tubeNonstatRawTemporalAmplitude high false e L Q j χ ζ FreqMid D E i z w t:=by
  intro μ ν
  let x:TubePacketCoord:=(w,(z,t))
  let p:=tubeCriticalPacketParam (tubeFixedScale (1/i.R) i.q i.η i.g) ν x
  let A:=i.g*Real.sqrt t*Real.sqrt w
  let B:=tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/i.R) i.q i.η i.g
  let W:=fun θ:ℝ=>wave (μ*tubeAngularPhase A ν θ)
  let F:=fun θ:ℝ=>W θ*B (x,θ)
  have hμ:0<μ:=lt_of_lt_of_le (sq_pos_of_pos (zero_lt_one.trans_le i.hq)) (tubeNonstatMu_ge_square i)
  have hA:tubeCriticalAmpParam p=A:=rfl
  have hW(θ:ℝ):W θ=wave (μ*A*Real.cos θ-(i.n:ℝ)*θ):=by
    unfold W
    congr 1
    unfold tubeAngularPhase ν
    field_simp [hμ.ne'] <;> ring
  have hFull:tubeEqualEnergyFullAngular high e L Q j χ ζ FreqMid D E i.R i.q i.η i.g i.n z w t=
      ∫ θ in 0..2*Real.pi,F θ:=by
    unfold tubeEqualEnergyFullAngular
    apply intervalIntegral.integral_congr
    intro θ _
    unfold F
    rw [hW]
    have he:μ*A*Real.cos θ= i.R*i.q^2*i.η*i.g*Real.sqrt t*Real.sqrt w*Real.cos θ:=by
      unfold μ A tubeNonstatMu
      ring
    rw [he]
    exact mul_comm _ _
  have hc0:tubeCriticalBranch false p=tubeAngularCritical0 A ν:=by
    unfold tubeCriticalBranch
    simp only [Bool.false_eq_true,if_false,hA] <;> rfl
  have hcπ:tubeCriticalBranch true p=tubeAngularCriticalPi A ν:=by
    unfold tubeCriticalBranch
    simp only [if_true,hA] <;> rfl
  have h0:tubeCriticalRawBranchAmplitude high false e L Q j χ ζ FreqMid D E
      (1/i.R) i.q i.η i.g μ ν z w t=
      ∫ θ in tubeAngularCritical0 A ν-1/4..tubeAngularCritical0 A ν+1/4,
        (tubeAngularMask0Dot A ν θ:ℂ)*F θ:=by
    unfold tubeCriticalRawBranchAmplitude
    change (∫ θ in tubeCriticalBranch false p-1/4..tubeCriticalBranch false p+1/4,_) =_
    rw [hc0]
    apply intervalIntegral.integral_congr
    intro θ _
    unfold F W tubeCriticalPartitionWeight
    simp only [Bool.false_eq_true,if_false]

    rw [hA,hc0,show tubeAngularCritical0 A ν+(θ-tubeAngularCritical0 A ν)=θ by ring]
    dsimp only [B,x,p,tubeCriticalPacketParam]
    ring
  have hπ:tubeCriticalRawBranchAmplitude high true e L Q j χ ζ FreqMid D E
      (1/i.R) i.q i.η i.g μ ν z w t=
      ∫ θ in tubeAngularCriticalPi A ν-1/4..tubeAngularCriticalPi A ν+1/4,
        (tubeAngularMaskPiDot A ν θ:ℂ)*F θ:=by
    unfold tubeCriticalRawBranchAmplitude
    change (∫ θ in tubeCriticalBranch true p-1/4..tubeCriticalBranch true p+1/4,_) =_
    rw [hcπ]
    apply intervalIntegral.integral_congr
    intro θ _
    unfold F W tubeCriticalPartitionWeight
    simp only [if_true]
    rw [hA,hcπ,show tubeAngularCriticalPi A ν+(θ-tubeAngularCriticalPi A ν)=θ by ring]
    dsimp only [B,x,p,tubeCriticalPacketParam]
    ring
  have hrest:tubeNonstatRawTemporalAmplitude high false e L Q j χ ζ FreqMid D E i z w t=
      ∫ θ in (-(Real.pi/2))..3*Real.pi/2,(tubeAngularMaskRestDot A ν θ:ℂ)*F θ:=by
    unfold tubeNonstatRawTemporalAmplitude
    rw [←tubeNonstatSmallRest_shift_exact high e L Q j χ ζ FreqMid D E i x]
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only [F]
    rw [hW]
    unfold tubeNonstatPhysicalAngularPoint wave
    simp only [Bool.false_eq_true,ite_false,B,x,μ,ν,A]
    rw [mul_comm Complex.I]
    ring
  rw [hFull,h0,hπ,hrest]
  by_cases hx:(x,0) ∈ tubeNonstatDESupport i.g D E
  · have hE:=hES hx.2
    have hm:0<min a c:=lt_min ha hc
    have hLower:gmin*min a c≤|A|:=by
      unfold A
      rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Real.sqrt_nonneg _)]
      calc
        _=gmin*Real.sqrt (min a c)*Real.sqrt (min a c):=by rw [mul_assoc,Real.mul_self_sqrt hm.le]
        _≤_:=mul_le_mul (mul_le_mul i.hgmin (Real.sqrt_le_sqrt ((min_le_right _ _).trans hE.1.1))
          (Real.sqrt_nonneg _) (abs_nonneg _)) (Real.sqrt_le_sqrt ((min_le_left _ _).trans hE.2.1))
          (Real.sqrt_nonneg _) (by positivity)
    have hApos:0 < |A|:=(mul_pos hgmin hm).trans_le hLower
    have hν0:0≤ν:=div_nonneg (Nat.cast_nonneg _) hμ.le
    have hνb:ν≤νmax:=i.hν rfl
    have hRatio:|ν/A|≤1/4:=by
      rw [abs_div,abs_of_nonneg hν0]
      apply (div_le_iff₀ hApos).mpr
      linarith only [hνb,hνmax,hLower]
    have hwCont:Continuous W:=by unfold W wave tubeAngularPhase;fun_prop
    have hF:Continuous F:=hwCont.mul (hBase.comp (by fun_prop))
    have hWper:Function.Periodic W (2*Real.pi):=
      tube_angular_phase_exp_periodic_dot A μ hμ.ne' i.n
    have hBper:=tubeNonstatBase_periodic high e L Q j χ ζ FreqMid D E (1/i.R) i.q i.η i.g x
    have hPer:Function.Periodic F (2*Real.pi):=by
      intro θ
      unfold F
      rw [hWper θ,show B (x,θ+2*Real.pi)=B (x,θ) from hBper θ]
    exact tube_angular_partition_local_integrals_dot hRatio hF hPer
  · have hB0(θ:ℝ):B (x,θ)=0:=by
      by_contra hn
      exact hx (tubeNonstatBase_tsupport high e L Q j χ ζ FreqMid D E
        (1/i.R) i.q i.η i.g (a:=(x,θ)) (subset_tsupport B hn))
    have hF0(θ:ℝ):F θ=0:=by simp [F,hB0]
    simp [hF0]

#print axioms tube_equal_energy_fixedg_raw_kernel_eq
#print axioms tube_equal_energy_large_angular_exact
#print axioms tube_equal_energy_small_angular_exact
end Wigner.Opposing.Tube
