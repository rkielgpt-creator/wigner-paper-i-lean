module
public import WignerOpposingTubeCriticalActualPacketFamilyDot
public import WignerOpposingTubeNonstatTemporalActualBoundsDot
@[expose] public section

/-! The actual high/intermediate critical stationary angular
operator satisfies the manuscript refined and rough temporal
bounds. Geometry and the small phase threshold are chosen FIRST,
before χ or any amplitude cutoff. The only angular decay factor is
the actual μ^-1/2 from the exact Fresnel change of variables. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open Flandrin.OpposingTemporal.Stationary Flandrin.OpposingTemporal.Stationary.Local
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)
open scoped ContDiff Interval Topology
attribute [local instance] Measure.Subtype.measureSpace

theorem tube_actual_critical_temporal_bounds
    {e a b c d z₀ z₁ r ηmax g₀ G νmax:ℝ}
    (hr:0<r) (hza:0<z₀-r) (haa:0<a-r) (hca:0<c-r)
    (hηmax:0≤ηmax) (hg₀:0<g₀) (hG:0≤G)
    (hab:a≤b) (hcd:c≤d) (hz:z₀≤z₁)
    (hsmall:2*shearB e*(ηmax*G)≤1) (hsmall2:shearB e*(ηmax*G)^2<1)
    (hνchart:νmax<g₀*min a c/4)
    (hνfield:νmax≤g₀*Real.sqrt (c-r)*Real.sqrt (a-r)/4):
    ∃ hmax:ℝ,0<hmax ∧ hmax≤1 ∧
      ∀ (high:Bool) (Q:ℝ) (j:ℕ) (positive flip:Bool)
        {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
        (hχS:tsupport χ⊆Icc (-1/(16*shearB e)) (1/(16*shearB e)))
        {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ) {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
        {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E)
        (hz2:high=true→z₁≤2)
        (hDS:tsupport D⊆Icc z₀ z₁×ˢ univ) (hES:tsupport E⊆Ioo c d×ˢ Ioo a b),
      ∃ K J:ℝ,0≤K ∧0≤J ∧∀ i:TubeCriticalTemporalIndex (ηmax*G) g₀ G νmax hmax,
        i.flip=flip→i.η≤ηmax→1≤ i.R*i.η→(high=false→i.q=1)→
        (if positive then g₀≤ i.g else i.g≤-g₀)→∀ f:energy a b,
        let F:=applyKernel (tubeCriticalRawTemporalKernel high e L Q j χ ζ FreqMid D E z₀ z₁ i) f
        MemLp F 2 ∧ ltwo F≤K*Real.sqrt (i.R*i.q)*(Real.sqrt (tubeCriticalPhysicalMu i))⁻¹*‖f‖ ∧
        ltwo F≤J*Real.sqrt i.q*(Real.sqrt (tubeCriticalPhysicalMu i))⁻¹*‖f‖:=by
  have hb:0<shearB e:=by unfold shearB;positivity
  have hz₀:0<z₀:=by linarith
  have ha:0<a:=by linarith
  have hc:0<c:=by linarith
  obtain ⟨hmax,hhmax,hhmax1,hUnit⟩:=tube_actual_critical_temporal_unit
    (G:=G) hb (mul_nonneg hηmax hG) hsmall2 hab hcd hz hr hza haa hca hg₀ hνfield
  refine ⟨hmax,hhmax,hhmax1,?_⟩
  intro high Q j positive flip L hL χ hχ hχS ζ hζ FreqMid hMid D E hD hE hz2 hDS hES
  obtain ⟨C,hC,hPacket⟩:=tube_actual_critical_packet_family high e Q j positive flip
    (hmax:=hmax) hL hχ hχS hζ hMid hD hE
    hz₀ ha hc hηmax hg₀ hG hab hcd hz hz2 hDS hES hsmall hsmall2 hνchart
  obtain ⟨K,J,hEst⟩:=hUnit C
  refine ⟨max 0 K,max 0 J,le_max_left _ _,le_max_left _ _,?_⟩
  intro i hflip hiη hRη hqone hSign f
  obtain ⟨H,hP,hRaw⟩:=hPacket i hflip hiη hRη hqone hSign
  let T:=original z₀ z₁ (i.R*i.q) 1 (tubeCriticalFullPhase (shearB e) i) H
  let s:ℝ:=(Real.sqrt (tubeCriticalPhysicalMu i))⁻¹
  have hs:0≤s:=inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hRawK:tubeCriticalRawTemporalKernel high e L Q j χ ζ FreqMid D E z₀ z₁ i=
    fun t w=>(s:ℂ)*T t w:=by
    funext t w
    exact hRaw t w
  have hN:=hEst i H hP f
  change MemLp (applyKernel T f) 2 ∧
    ltwo (applyKernel T f)≤K*(Real.sqrt (i.R*i.q)*1)*‖f‖ ∧
    ltwo (applyKernel T f)≤J*Real.sqrt i.q*‖f‖ at hN
  change MemLp (applyKernel (tubeCriticalRawTemporalKernel high e L Q j χ ζ FreqMid D E z₀ z₁ i) f) 2 ∧ _ ∧ _
  rw [hRawK,tube_temporal_applyKernel_const_mul]
  refine ⟨?_,?_,?_⟩
  · exact hN.1.const_smul (s:ℂ)
  · rw [tube_temporal_ltwo_real_mul,abs_of_nonneg hs]
    have hn:=mul_le_mul_of_nonneg_left hN.2.1 hs
    have hK:=mul_le_mul_of_nonneg_right (le_max_right 0 K) (Real.sqrt_nonneg (i.R*i.q))
    have hK':=mul_le_mul_of_nonneg_right hK (norm_nonneg f)
    calc
      _≤s*(K*(Real.sqrt (i.R*i.q)*1)*‖f‖):=hn
      _=s*(K*Real.sqrt (i.R*i.q)*‖f‖):=by ring
      _≤s*((max 0 K)*Real.sqrt (i.R*i.q)*‖f‖):=mul_le_mul_of_nonneg_left hK' hs
      _=_:=by ring
  · rw [tube_temporal_ltwo_real_mul,abs_of_nonneg hs]
    have hJ:=mul_le_mul_of_nonneg_right (le_max_right 0 J) (Real.sqrt_nonneg i.q)
    have hJ':=mul_le_mul_of_nonneg_right hJ (norm_nonneg f)
    calc
      _≤s*(J*Real.sqrt i.q*‖f‖):=mul_le_mul_of_nonneg_left hN.2.2 hs
      _≤s*((max 0 J)*Real.sqrt i.q*‖f‖):=mul_le_mul_of_nonneg_left hJ' hs
      _=_:=by ring

#print axioms tube_actual_critical_temporal_bounds
end Wigner.Opposing.Tube
