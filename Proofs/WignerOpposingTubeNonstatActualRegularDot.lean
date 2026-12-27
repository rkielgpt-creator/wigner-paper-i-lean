module
public import WignerOpposingTubeNonstatActualFamilyDot
@[expose] public section

/-! All actual support, smoothness, phase derivative, guarded
reciprocal and periodicity premises needed by the checked general
periodic angular IBP estimate. No implicit nonstationary
condition is assumed for the physical family. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)
open scoped ContDiff Topology

theorem tubeNonstatActualPhase_smooth {high large:Bool} {ηmax gmin G νmax rmax ε:ℝ}
    (hε:0<ε) (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax):
    ContDiff ℝ ∞ (tubeNonstatActualPhase large ε i):=by
  exact (tubeNonstatPhase_joint_smooth large hε).comp
    (show ContDiff ℝ ∞ (fun y:TubeNonstatFreeCoord×ℝ=>((i.g,tubeNonstatActualRatio i),y))
      from by fun_prop)

theorem tubeNonstatActualSlope_smooth {high large:Bool} {ηmax gmin G νmax rmax ε:ℝ}
    (hε:0<ε) (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax):
    ContDiff ℝ ∞ (tubeNonstatActualSlope large ε i):=by
  exact (tubeNonstatSlope_joint_smooth large hε).comp
    (show ContDiff ℝ ∞ (fun y:TubeNonstatFreeCoord×ℝ=>((i.g,tubeNonstatActualRatio i),y))
      from by fun_prop)

theorem tubeNonstatActualReciprocal_smooth {high large:Bool} {ηmax gmin G νmax rmax ε:ℝ}
    (hε:0<ε) (hgmin:0<gmin) (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax):
    ContDiff ℝ ∞ (tubeNonstatActualReciprocal large ε gmin i):=by
  have hd:0<(if large then (1/2:ℝ) else 2*(gmin*ε)*tubeAngularPartitionInnerDot):=by
    have hInner:=tube_angular_partition_inner_outer_dot.1
    split
    · exact div_pos zero_lt_one zero_lt_two
    · exact mul_pos (mul_pos zero_lt_two (mul_pos hgmin hε)) hInner
  unfold tubeNonstatActualReciprocal
  exact (tubeGuardedReciprocal_smooth hd).comp (tubeNonstatActualSlope_smooth hε i)

theorem tubeNonstatActualPhase_deriv {high large:Bool} {ηmax gmin G νmax rmax ε:ℝ}
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax)
    (x:TubeNonstatFreeCoord) (θ:ℝ):
    HasDerivAt (fun t=>tubeNonstatActualPhase large ε i (x,t))
      (tubeNonstatActualSlope large ε i (x,θ)) θ:=
  tubeNonstatPhase_derivative large ε i.g (tubeNonstatActualRatio i) x θ

theorem tubeNonstatActualReciprocal_periodic {high large:Bool} {ηmax gmin G νmax rmax ε:ℝ}
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax) (x:TubeNonstatFreeCoord):
    Function.Periodic (fun θ=>tubeNonstatActualReciprocal large ε gmin i (x,θ)) (2*Real.pi):=
  tubeNonstatReciprocal_periodic large _ ε i.g _ x

theorem tubeNonstatActualWave_periodic {high large:Bool} {ηmax gmin G νmax rmax ε:ℝ}
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax) (x:TubeNonstatFreeCoord):
    Function.Periodic (fun θ=>tubeAngularExp (tubeNonstatActualOscScale i)
      (tubeNonstatActualPhase large ε i (x,θ))) (2*Real.pi):=by
  have hμ:0<tubeNonstatMu i:=lt_of_lt_of_le (sq_pos_of_pos (zero_lt_one.trans_le i.hq)) (tubeNonstatMu_ge_square i)
  cases large
  · exact tubeNonstatSmall_wave_periodic ε i.g (tubeNonstatMu i) hμ.ne' i.n x
  · have hnR:0<(i.n:ℝ):=hμ.trans_le (i.hlarge rfl).1
    have hn:0< i.n:=by exact_mod_cast hnR
    exact tubeNonstatLarge_wave_periodic ε i.g (tubeNonstatMu i/(i.n:ℝ)) hn x

theorem tubeNonstatActualAmplitude_smooth (high large:Bool) (e Q ε:ℝ) (j:ℕ)
    {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ) {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E)
    {z₀ z₁ a b c d ηmax gmin G νmax rmax:ℝ}
    (hz₀:0<z₀) (ha:0<a) (hc:0<c) (hgmin:0<gmin) (hG:0≤G)
    (hDS:tsupport D⊆Icc z₀ z₁×ˢ univ) (hES:tsupport E⊆Icc c d×ˢ Icc a b)
    (hsmall:2*shearB e*(ηmax*G)≤1) (hsmall2:shearB e*(ηmax*G)^2<1)
    (hε:0<ε) (hνmax:νmax<gmin*ε/4)
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax):
    ContDiff ℝ ∞ (tubeNonstatActualAmplitude high large e L Q ε j χ ζ FreqMid D E i):=by
  have hg:i.g≠0:=by intro h;have hh:=i.hgmin;rw [h,abs_zero] at hh;linarith
  obtain ⟨hγ,hγ2⟩:=tubeNonstatGamma_small i.hη i.hηmax hG i.hgmax hsmall hsmall2
  have hB:=tubeNonstatBase_smooth high e Q j hL hχ hζ hMid hD hE hz₀ ha hc hDS hES
    (one_div_pos.mpr (zero_lt_one.trans_le i.hR)) (zero_lt_one.trans_le i.hq) i.hη hg hγ hγ2
  cases large
  · have hν:=tubeNonstatActualRatio_mem i
    have hW:=tubeNonstatRestMask_smooth hε hgmin i.hgmin hν.1 hν.2 hνmax
    exact hB.mul (Complex.ofRealCLM.contDiff.comp hW)
  · exact hB

theorem tubeNonstatActualAmplitude_tsupport (high large:Bool) (e L Q ε:ℝ) (j:ℕ)
    (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) {ηmax gmin G νmax rmax:ℝ}
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax):
    tsupport (tubeNonstatActualAmplitude high large e L Q ε j χ ζ FreqMid D E i)⊆
      tubeNonstatDESupport i.g D E:=by
  let B₀:=tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/i.R) i.q i.η i.g
  have hB:=tubeNonstatBase_tsupport high e L Q j χ ζ FreqMid D E (1/i.R) i.q i.η i.g
  apply closure_minimal _ (tubeNonstatDESupport_closed i.g D E)
  intro y hy
  apply hB
  apply subset_tsupport
  by_contra h
  have hzero : tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/i.R) i.q i.η i.g y = 0 := not_ne_iff.mp h
  exact hy (by simp only [tubeNonstatActualAmplitude,hzero,zero_mul,ite_self])

theorem tubeNonstatActualAmplitude_periodic (high large:Bool) (e L Q ε:ℝ) (j:ℕ)
    (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) {ηmax gmin G νmax rmax:ℝ}
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax) (x:TubeNonstatFreeCoord):
    Function.Periodic (fun θ=>tubeNonstatActualAmplitude high large e L Q ε j χ ζ FreqMid D E i (x,θ))
      (2*Real.pi):=by
  have hB:=tubeNonstatBase_periodic high e L Q j χ ζ FreqMid D E (1/i.R) i.q i.η i.g x
  by_cases h:large=true
  · intro θ
    simpa [tubeNonstatActualAmplitude,h] using hB θ
  · intro θ
    have hb:=hB θ
    change tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/i.R) i.q i.η i.g (x,θ+2*Real.pi)=_ at hb
    have hw:=tubeNonstatRestMask_periodic ε i.g (tubeNonstatActualRatio i) x θ
    change tubeNonstatRestMask ε i.g (tubeNonstatActualRatio i) (x,θ+2*Real.pi)=_ at hw
    change tubeNonstatActualAmplitude high large e L Q ε j χ ζ FreqMid D E i (x,θ+2*Real.pi)=_
    simp only [tubeNonstatActualAmplitude,ite_eq_right h,hb,hw]

theorem tubeNonstatActualReciprocal_on_support (high large:Bool) (e L Q ε:ℝ) (j:ℕ)
    (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ)
    {a b c d ηmax gmin G νmax rmax:ℝ}
    (hε:0<ε) (hgmin:0<gmin) (hG:0≤G) (hνmax:νmax<gmin*ε/4)
    (hεa:2*ε≤a) (hεc:2*ε≤c)
    (hES:tsupport E⊆Icc c d×ˢ Icc a b)
    (hrmax:rmax*(G*Real.sqrt d*Real.sqrt b)≤1/2)
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax):
    ∀ y∈tsupport (tubeNonstatActualAmplitude high large e L Q ε j χ ζ FreqMid D E i),
      tubeNonstatActualReciprocal large ε gmin i y*tubeNonstatActualSlope large ε i y=1:=by
  cases large
  · let B₀:=tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/i.R) i.q i.η i.g
    have hν:=tubeNonstatActualRatio_mem i
    exact (tubeNonstatSmall_guarded_reciprocal_on_support hε hgmin i.hgmin hν.1 hν.2 hνmax B₀).2
  · apply tubeNonstatLarge_guarded_reciprocal_on_support
    intro y hy
    have hE:=hES ((tubeNonstatActualAmplitude_tsupport high true e L Q ε j χ ζ FreqMid D E i hy).2)
    have hν:=tubeNonstatActualRatio_mem i
    have hU:2*ε≤y.1.2.2:=hεc.trans hE.1.1
    have hV:2*ε≤y.1.1:=hεa.trans hE.2.1
    rw [tubeNonstatA_exact hε y.1 hU hV,abs_mul,abs_of_nonneg hν.1,abs_mul,abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _≤rmax*(G*Real.sqrt d*Real.sqrt b):=
        mul_le_mul hν.2 (mul_le_mul (mul_le_mul i.hgmax (Real.sqrt_le_sqrt hE.1.2)
          (Real.sqrt_nonneg _) hG) (Real.sqrt_le_sqrt hE.2.2) (Real.sqrt_nonneg _) (by positivity))
          (by positivity) (hν.1.trans hν.2)
      _≤_:=hrmax

#print axioms tubeNonstatActualPhase_smooth
#print axioms tubeNonstatActualSlope_smooth
#print axioms tubeNonstatActualReciprocal_smooth
#print axioms tubeNonstatActualPhase_deriv
#print axioms tubeNonstatActualReciprocal_periodic
#print axioms tubeNonstatActualWave_periodic
#print axioms tubeNonstatActualAmplitude_smooth
#print axioms tubeNonstatActualAmplitude_tsupport
#print axioms tubeNonstatActualAmplitude_periodic
#print axioms tubeNonstatActualReciprocal_on_support
end Wigner.Opposing.Tube
