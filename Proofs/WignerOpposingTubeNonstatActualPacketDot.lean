module
public import WignerOpposingTubeNonstatActualUniformDot
@[expose] public section

/-! Literal actual normalized nonstationary angular integral and
its author temporal Amplitude/Packet. All periodic recurrence and
finite integration derivative estimates were actually native
checked in the preceding modern group. The present source
discharges the true physical family hypotheses and keeps explicit
the outside factor (p²/μ)². -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set
open Flandrin.OpposingTemporal.Stationary
open Flandrin.OpposingTemporal.Stationary.Local
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)
open scoped ContDiff Topology

def tubeNonstatActualNormalized (high large:Bool) (e L Q ε:ℝ) (j:ℕ) (χ:ℝ→ℂ)
    (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) {ηmax gmin G νmax rmax:ℝ}
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax):TubeNonstatFreeCoord→ℂ:=
  tubeNormalizedNonstationaryAngular
    (tubeNonstatActualPhase large ε)
    (tubeNonstatActualAmplitude high large e L Q ε j χ ζ FreqMid D E)
    tubeNonstatActualOscScale tubeNonstatMu (fun i=>i.q) i

def tubeNonstatActualTemporalAmplitude (high large:Bool) (e L Q ε:ℝ) (j:ℕ) (χ:ℝ→ℂ)
    (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) {ηmax gmin G νmax rmax:ℝ}
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax) (z w t:ℝ):ℂ:=
  tubeNonstatActualNormalized high large e L Q ε j χ ζ FreqMid D E i (w,(z,t))

theorem tube_actual_nonstat_normalized_uniform_jets
    (high large:Bool) (e Q ε:ℝ) (j:ℕ)
    {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    (hχS:tsupport χ⊆Icc (-1/(16*shearB e)) (1/(16*shearB e)))
    {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ) {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E)
    {z₀ z₁ a b c d ηmax gmin G νmax rmax:ℝ}
    (hz₀:0<z₀) (ha:0<a) (hc:0<c) (hη:0≤ηmax) (hgmin:0<gmin) (hG:0≤G)
    (hDS:tsupport D⊆Icc z₀ z₁×ˢ univ) (hES:tsupport E⊆Icc c d×ˢ Icc a b)
    (hz2:high=true→z₁≤2)
    (hsmall:2*shearB e*(ηmax*G)≤1) (hsmall2:shearB e*(ηmax*G)^2<1)
    (hε:0<ε) (hνmax:νmax<gmin*ε/4)
    (hεa:2*ε≤a) (hεc:2*ε≤c) (hrmax:rmax*(G*Real.sqrt d*Real.sqrt b)≤1/2):
    let ι:=TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax
    ∀ k≤10,∃ C:ℝ,0<C ∧∀i:ι,∀x∈tubeNonstatBox a b c d z₀ z₁,
      ‖iteratedFDeriv ℝ k (tubeNonstatActualNormalized high large e L Q ε j χ ζ FreqMid D E i) x‖≤C*i.q^k:=by
  intro ι
  let ψ:ι→TubeNonstatFreeCoord×ℝ→ℝ:=tubeNonstatActualPhase large ε
  let slope:ι→TubeNonstatFreeCoord×ℝ→ℝ:=tubeNonstatActualSlope large ε
  let Qφ:ι→TubeNonstatFreeCoord×ℝ→ℝ:=tubeNonstatActualReciprocal large ε gmin
  let B:ι→TubeNonstatFreeCoord×ℝ→ℂ:=tubeNonstatActualAmplitude high large e L Q ε j χ ζ FreqMid D E
  let X:ι→Set TubeNonstatFreeCoord:=fun _=>tubeNonstatBox a b c d z₀ z₁
  have hψ:∀i:ι,ContDiff ℝ ∞ (ψ i):=tubeNonstatActualPhase_smooth hε
  have hSl:∀i:ι,Continuous (slope i):=fun i=>(tubeNonstatActualSlope_smooth hε i).continuous
  have hQφ:∀i:ι,ContDiff ℝ ∞ (Qφ i):=tubeNonstatActualReciprocal_smooth hε hgmin
  have hB:∀i:ι,ContDiff ℝ ∞ (B i):=tubeNonstatActualAmplitude_smooth high large e Q ε j
    hL hχ hζ hMid hD hE hz₀ ha hc hgmin hG hDS hES hsmall hsmall2 hε hνmax
  have hRecip:∀i:ι,∀y∈tsupport (B i),Qφ i y*slope i y=1:=
    tubeNonstatActualReciprocal_on_support high large e L Q ε j χ ζ FreqMid D E hε hgmin hG hνmax
      hεa hεc hES hrmax
  have hΨJ:∀k:ℕ,∃ C:ℝ,0<C ∧∀i:ι,∀y∈X i×ˢ Icc (0:ℝ) (2*Real.pi),
      ‖iteratedFDeriv ℝ k (ψ i) y‖≤C:=by
    intro k
    obtain ⟨C,D,hC,hD,hJ⟩:=tubeNonstat_phase_and_reciprocal_uniform high large hε hgmin a b c d z₀ z₁ k
    exact ⟨C,hC,fun i y hy=>(hJ i y hy).1⟩
  have hQJ:∀k:ℕ,∃ C:ℝ,0<C ∧∀i:ι,∀y∈X i×ˢ Icc (0:ℝ) (2*Real.pi),
      ‖iteratedFDeriv ℝ k (Qφ i) y‖≤C:=by
    intro k
    obtain ⟨C,D,hC,hD,hJ⟩:=tubeNonstat_phase_and_reciprocal_uniform high large hε hgmin a b c d z₀ z₁ k
    exact ⟨D,hD,fun i y hy=>(hJ i y hy).2⟩
  have hBJ:∀k:ℕ,∃ C:ℝ,0<C ∧∀i:ι,∀y∈X i×ˢ Icc (0:ℝ) (2*Real.pi),
      ‖iteratedFDeriv ℝ k (B i) y‖≤C*i.q^k:=
    fun k=>tubeNonstat_actual_amplitude_uniform_jets high large e Q ε j k hL hχ hχS hζ hMid hD hE
      hz₀ ha hc hη hgmin hG hDS hES hz2 hsmall hsmall2 hε hνmax
  exact tube_periodic_nonstationary_normalized_jets ψ slope Qφ B
    tubeNonstatActualOscScale tubeNonstatMu (fun i=>i.q) X
    hψ hSl hQφ hB (fun i=>i.hq) tubeNonstatMu_ge_square tubeNonstatActualOscScale_ge_mu
    tubeNonstatActualPhase_deriv tubeNonstatActualReciprocal_periodic
    (tubeNonstatActualAmplitude_periodic high large e L Q ε j χ ζ FreqMid D E)
    tubeNonstatActualWave_periodic hRecip hΨJ hQJ hBJ

theorem tubeNonstatActualNormalized_smooth
    (high large:Bool) (e L Q ε:ℝ) (j:ℕ) (χ:ℝ→ℂ)
    (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ)
    {ηmax gmin G νmax rmax:ℝ} (hε:0<ε)
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax)
    (hB:ContDiff ℝ ∞ (tubeNonstatActualAmplitude high large e L Q ε j χ ζ FreqMid D E i)):
    ContDiff ℝ ∞ (tubeNonstatActualNormalized high large e L Q ε j χ ζ FreqMid D E i):=by
  let F:=fun y=>tubeNonstatActualAmplitude high large e L Q ε j χ ζ FreqMid D E i y*
    tubeAngularExp (tubeNonstatActualOscScale i) (tubeNonstatActualPhase large ε i y)
  have hF:ContDiff ℝ ∞ F:=hB.mul
    ((tubeAngularExp_smooth (tubeNonstatActualOscScale i)).comp (tubeNonstatActualPhase_smooth hε i))
  change ContDiff ℝ ∞ (fun x=>((tubeNonstatMu i)/i.q^2)^2 • tubeCircleIntegral F x)
  exact (show ContDiff ℝ ∞ (fun _ :TubeNonstatFreeCoord=>((tubeNonstatMu i)/i.q^2)^2)
    from contDiff_const).smul (tubeCircleIntegral_smooth hF)

def tubeNonstatActualTemporalSupport (g:ℝ) (D E:ℝ×ℝ→ℝ):Set TubeNonstatFreeCoord:=
  (fun x=>(x.2.1,g)) ⁻¹' tsupport D ∩(fun x=>(x.2.2,x.1)) ⁻¹' tsupport E

theorem tubeNonstatActualNormalized_tsupport
    (high large:Bool) (e L Q ε:ℝ) (j:ℕ) (χ:ℝ→ℂ)
    (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ)
    {ηmax gmin G νmax rmax:ℝ} (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax):
    tsupport (tubeNonstatActualNormalized high large e L Q ε j χ ζ FreqMid D E i)⊆
      tubeNonstatActualTemporalSupport i.g D E:=by
  let S:=tubeNonstatActualTemporalSupport i.g D E
  have hS:IsClosed S:=((isClosed_tsupport D).preimage (by fun_prop)).inter
    ((isClosed_tsupport E).preimage (by fun_prop))
  have hB:=tubeNonstatActualAmplitude_tsupport high large e L Q ε j χ ζ FreqMid D E i
  apply closure_minimal _ hS
  intro x hx
  by_contra h
  have h0(θ:ℝ):tubeNonstatActualAmplitude high large e L Q ε j χ ζ FreqMid D E i (x,θ)=0:=by
    by_contra hn
    exact h (hB (subset_tsupport _ hn))
  apply hx
  unfold tubeNonstatActualNormalized tubeNormalizedNonstationaryAngular tubePeriodicAngularIntegral
  simp [h0]

/-- The literal actual nonstationary physical Packet. The normalized
angular amplitude has fixed-order derivatives C q^k, preserving the
original physical support. Angular μ-decay remains the explicit
outside factor (q²/μ)², not hidden in this uniform C. -/
theorem tube_actual_nonstat_temporal_packet
    (high large:Bool) (e Q ε:ℝ) (j:ℕ)
    {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    (hχS:tsupport χ⊆Icc (-1/(16*shearB e)) (1/(16*shearB e)))
    {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ) {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E)
    {z₀ z₁ a b c d ηmax gmin G νmax rmax:ℝ}
    (hz₀:0<z₀) (ha:0<a) (hc:0<c) (hη:0≤ηmax) (hgmin:0<gmin) (hG:0≤G)
    (hab:a≤b) (hcd:c≤d) (hz:z₀≤z₁)
    (hDS:tsupport D⊆Icc z₀ z₁×ˢ univ) (hES:tsupport E⊆Ioo c d×ˢ Ioo a b)
    (hz2:high=true→z₁≤2)
    (hsmall:2*shearB e*(ηmax*G)≤1) (hsmall2:shearB e*(ηmax*G)^2<1)
    (hε:0<ε) (hνmax:νmax<gmin*ε/4)
    (hεa:2*ε≤a) (hεc:2*ε≤c) (hrmax:rmax*(G*Real.sqrt d*Real.sqrt b)≤1/2):
    let ι:=TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax
    ∃ C:ℝ,0<C ∧∀ i:ι,
      Amplitude a b c d z₀ z₁ C i.q (tubeNonstatActualTemporalAmplitude high large e L Q ε j χ ζ FreqMid D E i) ∧
      Packet a b c d z₀ z₁ C (i.R*i.q) i.q 1
        (tubeNonstatActualTemporalAmplitude high large e L Q ε j χ ζ FreqMid D E i):=by
  intro ι
  have hESclosed:tsupport E⊆Icc c d×ˢ Icc a b:=hES.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hJ:=tube_actual_nonstat_normalized_uniform_jets high large e Q ε j hL hχ hχS hζ hMid hD hE
    hz₀ ha hc hη hgmin hG hDS hESclosed hz2 hsmall hsmall2 hε hνmax hεa hεc hrmax
  let C:ℕ→ℝ:=fun n=>if h:n≤10 then Classical.choose (hJ n h) else 1
  have hC:∀n,0<C n:=by
    intro n
    unfold C
    split
    · exact (Classical.choose_spec (hJ n ‹_›)).1
    · norm_num
  obtain ⟨C₀,c₀,hC₀,hc₀,hBounds⟩:=tube_finite_uniform_pos_constants C (fun _=>1) hC (fun _=>zero_lt_one) 10
  refine ⟨C₀,hC₀,?_⟩
  intro i
  let F:=tubeNonstatActualTemporalAmplitude high large e L Q ε j χ ζ FreqMid D E i
  let N:=tubeNonstatActualNormalized high large e L Q ε j χ ζ FreqMid D E i
  have hB:=tubeNonstatActualAmplitude_smooth high large e Q ε j hL hχ hζ hMid hD hE
    hz₀ ha hc hgmin hG hDS hESclosed hsmall hsmall2 hε hνmax i
  have hN:ContDiff ℝ ∞ N:=tubeNonstatActualNormalized_smooth high large e L Q ε j χ ζ FreqMid D E hε i hB
  have hNS:=tubeNonstatActualNormalized_tsupport high large e L Q ε j χ ζ FreqMid D E i
  have hAmp:Amplitude a b c d z₀ z₁ C₀ i.q F:=by
    refine ⟨hC₀.le,?_,fun _ _=>hN.contDiffAt,?_⟩
    · intro x hx
      have h:=hNS hx
      exact ⟨(hES h.2).2,(hDS h.1).1,(hES h.2).1⟩
    · intro n hn x hx
      change ‖iteratedFDeriv ℝ n N x‖≤C₀*i.q^n
      have hSpec:= (Classical.choose_spec (hJ n hn)).2 i x hx
      have hCn:C n=Classical.choose (hJ n hn):=by simp [C,hn]
      exact hSpec.trans (mul_le_mul_of_nonneg_right (hCn ▸ (hBounds n hn).1) (pow_nonneg (zero_le_one.trans i.hq) _))
  have «hλ»:i.q^3≤ i.R*i.q:=calc
    _=i.q^2*i.q:=by ring
    _≤_:=mul_le_mul_of_nonneg_right i.hRet (zero_le_one.trans i.hq)
  exact ⟨hAmp,hAmp.packet hab hcd hz i.hq «hλ» (by norm_num) (by norm_num)⟩

#print axioms tube_actual_nonstat_normalized_uniform_jets
#print axioms tubeNonstatActualNormalized_smooth
#print axioms tubeNonstatActualNormalized_tsupport
#print axioms tube_actual_nonstat_temporal_packet
end Wigner.Opposing.Tube
