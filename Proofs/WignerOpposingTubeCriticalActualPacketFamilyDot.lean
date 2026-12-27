module
public import WignerOpposingTubeCriticalRawTemporalKernelDot
@[expose] public section

/-! Uniform actual critical Fresnel Packets for the single compact
signed parameter class. Both q=1 intermediate and q≥1 high are
included. The auxiliary Ω is chosen once before the family, is one
on true retained support, and disappears from the physical kernel.
No abstract Packet, inverse chart or angular estimate is assumed. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set
open Flandrin.OpposingTemporal
open Flandrin.OpposingTemporal.Stationary Flandrin.OpposingTemporal.Stationary.Local
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)
open scoped ContDiff Topology

theorem tubeCriticalSignedBand_abs_upper {g₀ G g:ℝ} (hg:g∈tubeAngularSignedBand g₀ G)
    (hg₀:0<g₀):|g|≤G:=by
  rcases hg with hg|hg
  · rw [abs_of_nonpos (by linarith [hg.2])]
    linarith [hg.1]
  · rw [abs_of_nonneg (hg₀.le.trans hg.1)]
    exact hg.2

/-- Normalize the high and intermediate chart Packet theorem to a
single statement with physical q and λ. This is only a notational
join of the two already literal chart proofs. -/
theorem tube_actual_critical_common_chart_packet
    (high:Bool) (e Q:ℝ) (j:ℕ) (positive flip:Bool)
    {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    (hχS:tsupport χ⊆Icc (-1/(16*shearB e)) (1/(16*shearB e)))
    {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ) {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E)
    {a b c d z₀ z₁:ℝ} (ha:0<a) (hc:0<c)
    (hab:a≤b) (hcd:c≤d) (hz:z₀≤z₁) (hz2:high=true→z₁≤2)
    (hDS:tsupport D⊆Icc z₀ z₁×ˢ univ) (hES:tsupport E⊆Ioo c d×ˢ Ioo a b)
    {Ω:TubeCriticalParam→ℝ} (hΩ:ContDiff ℝ ∞ Ω)
    (hΩC:HasCompactSupport Ω) (hΩD:tsupport Ω⊆tubeCriticalDomain e positive):
    ∃ C:ℝ,0<C ∧∀{R q η g:ℝ} (hR:1≤R) (hq:1≤q) (hRet:q^2≤R)
      (hη:0<η) (hq1:high=false→q=1) (n:ℕ),
      let μ:=R*q^2*η
      let ν:ℝ:=(n:ℝ)/μ
      let s:=tubeFixedScale (1/R) q η g
      let Lφ:=tubeCriticalSign positive flip*μ
      ∃ H:TubeCriticalParam×ℝ→ℂ,ContDiff ℝ ∞ H ∧
        Function.support H⊆tubeTriangular (tubeCriticalMorseCoord positive flip) ''
          (tubeCriticalParamSupport e χ D E Ω×ˢ Icc (-(1/8:ℝ)) (1/8)) ∧
        (∀ y∈tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4),
          H (tubeTriangular (tubeCriticalMorseCoord positive flip) y)*
            (tubeChartJacobian (tubeCriticalMorseCoord positive flip) y:ℂ)=
          tubeCriticalActualAmplitude high flip e L Q j q χ ζ FreqMid D E Ω y) ∧
        Packet a b c d z₀ z₁ C (R*q) q 1
          (tubeFresnelNormalizedAmplitude (tubeCriticalFixedMorseAmplitude s ν H) Lφ):=by
  cases high
  · obtain ⟨C,hC,hP⟩:=tube_actual_intermediate_critical_packet e Q j positive flip hL hχ hζ hMid hD hE
      ha hc hab hcd hz hDS hES hΩ hΩC hΩD
    refine ⟨C,hC,?_⟩
    intro R q η g hR hq hRet hη hq1 n
    have hqone:q=1:=hq1 rfl
    obtain ⟨H,M,hH,hS,hM,hM0,hId,hAmp,hPacket⟩:=hP (R:=R) (η:=η) (g:=g) hR hη n
    exact ⟨H,hH,hS,by simpa only [hqone] using hId,
      by simpa [hqone] using hPacket⟩
  · obtain ⟨C,hC,hP⟩:=tube_actual_high_critical_packet e Q j positive flip hL hχ hχS hζ hMid hD hE
      ha hc hab hcd hz (hz2 rfl) hDS hES hΩ hΩC hΩD
    refine ⟨C,hC,?_⟩
    intro R q η g hR hq hRet hη hq1 n
    obtain ⟨H,M,hH,hS,hM,hM0,hId,hAmp,hPacket⟩:=hP (R:=R) (q:=q) (η:=η) (g:=g) hR hq hRet hη n
    exact ⟨H,hH,hS,hId,hPacket⟩

/-- One actual normalized critical Packet and its exact raw physical
kernel, uniformly over all retained scales, after the genuine common
compact Ω construction. The only remaining conditions are the true
physical scale, sign and angular mode range. -/
theorem tube_actual_critical_packet_family
    (high:Bool) (e Q:ℝ) (j:ℕ) (positive flip:Bool)
    {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    (hχS:tsupport χ⊆Icc (-1/(16*shearB e)) (1/(16*shearB e)))
    {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ) {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E)
    {a b c d z₀ z₁ ηmax g₀ G νmax hmax:ℝ}
    (hz₀:0<z₀) (ha:0<a) (hc:0<c) (hηmax:0≤ηmax) (hg₀:0<g₀) (hG:0≤G)
    (hab:a≤b) (hcd:c≤d) (hz:z₀≤z₁) (hz2:high=true→z₁≤2)
    (hDS:tsupport D⊆Icc z₀ z₁×ˢ univ) (hES:tsupport E⊆Ioo c d×ˢ Ioo a b)
    (hsmall:2*shearB e*(ηmax*G)≤1) (hsmall2:shearB e*(ηmax*G)^2<1)
    (hνmax:νmax<g₀*min a c/4):
    ∃ C:ℝ,0<C ∧∀ i:TubeCriticalTemporalIndex (ηmax*G) g₀ G νmax hmax,
      i.flip=flip→i.η≤ηmax→1≤ i.R*i.η→(high=false→i.q=1)→
      (if positive then g₀≤ i.g else i.g≤-g₀)→
      ∃ H:ℝ→ℝ→ℝ→ℂ,Packet a b c d z₀ z₁ C (i.R*i.q) i.q 1 H ∧
        ∀ t w, tubeCriticalRawTemporalKernel high e L Q j χ ζ FreqMid D E z₀ z₁ i t w=
          (( (Real.sqrt (tubeCriticalPhysicalMu i))⁻¹:ℝ):ℂ)*
            original z₀ z₁ (i.R*i.q) 1 (tubeCriticalFullPhase (shearB e) i) H t w:=by
  let B:=tubeNonstatChartBound ηmax G z₁ b d
  let K:=tubeCriticalFixedCompact B ηmax g₀ G z₀ (min a c) νmax positive
  have hAmin:0<min a c:=lt_min ha hc
  have hKDom:K⊆tubeCriticalDomain e positive:=
    tubeCriticalFixedCompact_subset_domain e B ηmax g₀ G z₀ (min a c) νmax positive
      hηmax hg₀ hG hz₀ hAmin hsmall hsmall2 hνmax
  obtain ⟨Ω,hΩ,hΩC,hΩD,hΩOne⟩:=
    tubeCriticalFixedOmega_exists e B ηmax g₀ G z₀ (min a c) νmax positive
      hηmax hg₀ hG hz₀ hAmin hsmall hsmall2 hνmax hζ
  obtain ⟨C,hC,hP⟩:=tube_actual_critical_common_chart_packet high e Q j positive flip hL hχ hχS hζ hMid hD hE
    ha hc hab hcd hz hz2 hDS hES hΩ hΩC hΩD
  refine ⟨C,hC,?_⟩
  intro i hflip hiη hRη hqone hSign
  have hq0:0< i.q:=zero_lt_one.trans_le i.hq
  have hR0:0< i.R:=zero_lt_one.trans_le i.hR
  have hgabs:g₀≤|i.g|:=tube_angular_signed_band_lower_dot i.hg
  have hgmax:|i.g|≤G:=tubeCriticalSignedBand_abs_upper i.hg hg₀
  have hg:i.g≠0:=abs_pos.mp (hg₀.trans_le hgabs)
  have hb:0<shearB e:=by unfold shearB;positivity
  have hs1:2*shearB e*|i.η*i.g|≤1:=
    (mul_le_mul_of_nonneg_left i.hγ (by positivity)).trans hsmall
  have hs2:shearB e*(i.η*i.g)^2<1:=by
    have hsq:(i.η*i.g)^2≤(ηmax*G)^2:=by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) i.hγ 2
    exact (mul_le_mul_of_nonneg_left hsq hb.le).trans_lt hsmall2
  have hESclosed:tsupport E⊆Icc c d×ˢ Icc a b:=hES.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hBase:=tubeNonstatBase_smooth high e Q j hL hχ hζ hMid hD hE hz₀ ha hc hDS hESclosed
    (show 0<1/i.R by positivity) hq0 i.hη hg hs1 hs2
  obtain ⟨H,hH,hS,hId,hPacket⟩:=hP (R:=i.R) (q:=i.q) (η:=i.η) (g:=i.g)
    i.hR i.hq i.hRet i.hη hqone i.n
  let N:=tubeFresnelNormalizedAmplitude
    (tubeCriticalFixedMorseAmplitude (tubeFixedScale (1/i.R) i.q i.η i.g)
      (tubeCriticalTemporalNu i) H) (tubeCriticalSign positive flip*tubeCriticalPhysicalMu i)
  have hK(x:TubePacketCoord)(hx:(x,0) ∈ tubeNonstatDESupport i.g D E):
      tubeCriticalPhysicalParam i x∈K:=
    tubeCriticalFixedCompact_physical_mem positive i.hR i.hq i.hRet i.hη hiη hRη hgabs hgmax
      hSign i.hν hz₀ ha hc hDS hESclosed hx
  have hDom(x:TubePacketCoord)(hx:(x,0) ∈ tubeNonstatDESupport i.g D E):
      tubeCriticalPhysicalParam i x∈tubeCriticalDomain e positive:=hKDom (hK x hx)
  have hOne(x:TubePacketCoord)(hx:(x,0) ∈ tubeNonstatDESupport i.g D E):
      Ω (tubeCriticalPhysicalParam i x)=1:=hΩOne (hK x hx)
  refine ⟨N,hPacket,?_⟩
  apply tubeCriticalRawTemporalKernel_exact high e L Q j χ ζ FreqMid D E z₀ z₁ i N
  intro z w t
  rw [hflip]
  exact tubeCriticalRawBranch_exact high flip positive e L Q j χ ζ FreqMid D E Ω
    (tubeCriticalPhysicalMu_pos i) hBase.continuous hz₀ ha hc hDS hESclosed hΩD hDom hOne H hH hS hId z w t

#print axioms tubeCriticalSignedBand_abs_upper
#print axioms tube_actual_critical_common_chart_packet
#print axioms tube_actual_critical_packet_family
end Wigner.Opposing.Tube
