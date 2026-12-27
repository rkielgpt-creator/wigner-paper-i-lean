module
public import WignerOpposingTubeActualSmallFixedGDot
public import WignerOpposingTubeMiddleFixedGGeometryFirstDot
public import WignerOpposingTubeRetainedBaseScaleGuardDot
@[expose] public section

/-! Literal equal-energy high/intermediate fixed-l square estimate,
all angular regimes. The common temporal smallness threshold is
chosen before every physical cutoff. The actual zero inner-detuning
case is proved zero, and all other cases have μ≥q². The resulting
estimate is exactly the fixed-g squared hPacket consumed by the
physical signed-g accumulation; it must be summed at fixed l before
any angular supremum. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)
open scoped ContDiff Interval Topology
attribute [local instance] Measure.Subtype.measureSpace

def tubeEqualEnergyRegimeDecay (νmax rmax q μ:ℝ) (n:ℕ):ℝ:=
  if (n:ℝ)/μ≤νmax then tubeEqualEnergySmallDecay q μ
  else if μ≤(n:ℝ) ∧ μ/(n:ℝ)≤rmax then (q^2/μ)^2 else 1

theorem tube_equal_energy_middle_ratio {νmax rmax μ:ℝ} {n:ℕ}
    (hμ:0<μ) (hn:0<n) (hr:0<rmax) (hr1:rmax≤1)
    (hsmall:¬(n:ℝ)/μ≤νmax)
    (hlarge:¬(μ≤(n:ℝ) ∧ μ/(n:ℝ)≤rmax)):
    νmax<(n:ℝ)/μ ∧ (n:ℝ)/μ<1/rmax:=by
  refine ⟨lt_of_not_ge hsmall,?_⟩
  have hn0:0<(n:ℝ):=Nat.cast_pos.mpr hn
  by_cases h:μ≤(n:ℝ)
  · have h':rmax<μ/(n:ℝ):=lt_of_not_ge (fun hle=>hlarge ⟨h,hle⟩)
    apply (div_lt_div_iff₀ hμ hr).2
    have hMul: rmax*(n:ℝ)<μ:=(lt_div_iff₀ hn0).mp h'
    nlinarith only [hMul]
  · calc
      _<1:=(div_lt_one hμ).2 (lt_of_not_ge h)
      _≤1/rmax:=(one_le_div hr).2 hr1

theorem tube_equal_energy_angular_thresholds_exist
    {a b c d r gmin G:ℝ} (haa:0<a-r) (hca:0<c-r) (hr:0<r)
    (hgmin:0<gmin) (hG:0≤G):
    ∃ ε νmax rmax:ℝ,0<ε ∧0<νmax ∧0<rmax ∧ rmax≤1 ∧
      2*ε≤a ∧2*ε≤c ∧νmax<gmin*min a c/4 ∧
      νmax≤gmin*Real.sqrt (c-r)*Real.sqrt (a-r)/4 ∧
      νmax<gmin*ε/4 ∧rmax*(G*Real.sqrt d*Real.sqrt b)≤1/2:=by
  have ha:0<a:=by linarith
  have hc:0<c:=by linarith
  let ε:=min a c/4
  let νmax:=min (gmin*ε/8) (gmin*Real.sqrt (c-r)*Real.sqrt (a-r)/8)
  let C:=G*Real.sqrt d*Real.sqrt b
  let rmax:=1/(2*(1+C))
  have hε:0<ε:=div_pos (lt_min ha hc) (by norm_num)
  have hν:0<νmax:=lt_min (by positivity) (by positivity)
  have hC:0≤C:=by unfold C;positivity
  have hrmax:0<rmax:=by unfold rmax;positivity
  refine ⟨ε,νmax,rmax,hε,hν,hrmax,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold rmax
    apply (div_le_one (by positivity)).2
    linarith
  · unfold ε
    linarith [min_le_left a c, (lt_min ha hc).le]
  · unfold ε
    linarith [min_le_right a c, (lt_min ha hc).le]
  · have hνle:νmax≤gmin*ε/8:=min_le_left _ _
    change νmax≤gmin*(min a c/4)/8 at hνle
    have hp:0<gmin*min a c:=mul_pos hgmin (lt_min ha hc)
    nlinarith only [hνle,hp]
  · have hνle:νmax≤gmin*Real.sqrt (c-r)*Real.sqrt (a-r)/8:=min_le_right _ _
    have hp:0<gmin*Real.sqrt (c-r)*Real.sqrt (a-r):=by positivity
    exact hνle.trans (by linarith)
  · have hνle:νmax≤gmin*ε/8:=min_le_left _ _
    exact hνle.trans_lt (by linarith [mul_pos hgmin hε])
  · change rmax*C≤1/2
    unfold rmax
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0<2*(1+C))).2
    linarith

theorem tube_fixedg_square_bound_mono {B N J J' W:ℝ}
    (hN:0≤N) (hJ:0≤J) (hJJ':J≤J') (hW:0≤W)
    (hB:B≤(J*W)^2*N):B≤(J'*W)^2*N:=by
  exact hB.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg hJ hW) (mul_le_mul_of_nonneg_right hJJ' hW) 2) hN)

/-- Actual physical per-signed-g continuous-input fixed-l hPacket.
No Rη assumption is necessary: the original inner cutoff kills
that whole row if Rη≤1. The explicit function of n/μ retains the
small/middle/large distinction needed for the later fixed-l
dyadic summation. -/
theorem tube_actual_equal_energy_fixedg_geometry_first
    (high:Bool) {e a b c d z₀ z₁ r ηmax gmin G νmax rmax ε:ℝ}
    (hr:0<r) (hza:0<z₀-r) (haa:0<a-r) (hca:0<c-r)
    (hηmax:0≤ηmax) (hgmin:0<gmin) (hG:0≤G)
    (hab:a≤b) (hcd:c≤d) (hz:z₀≤z₁) (hz2:high=true→z₁≤2)
    (hsmall:2*shearB e*(ηmax*G)≤1) (hsmall2:shearB e*(ηmax*G)^2<1)
    (hνchart:νmax<gmin*min a c/4)
    (hνfield:νmax≤gmin*Real.sqrt (c-r)*Real.sqrt (a-r)/4)
    (hε:0<ε) (hνmax:νmax<gmin*ε/4) (hεa:2*ε≤a) (hεc:2*ε≤c)
    (hrmax:rmax*(G*Real.sqrt d*Real.sqrt b)≤1/2):
    ∃ hmax:ℝ,0<hmax ∧ hmax≤1 ∧
      ∀ (Q:ℝ) (j:ℕ) {L:ℝ} (hL:0<L) (hcap:4*Real.sqrt (shearB e)*G≤L)
        {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
        (hχS:tsupport χ⊆Icc (-1/(16*shearB e)) (1/(16*shearB e)))
        {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ) {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
        {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E)
        (hDS:tsupport D⊆Icc z₀ z₁×ˢ univ) (hES:tsupport E⊆Ioo c d×ˢ Ioo a b),
      ∃ J:ℝ,0≤J ∧∀{R q η g:ℝ},1≤R→1≤q→q^2≤R→
        0<η→η≤ηmax→gmin≤|g|→|g|≤G→(high=false→q=1)→q*η≤hmax→
        ∀ (l:ℕ) (f:C(TubeEnergyInterval a b,ℂ)),
          let μ:=R*q^2*η
          let M:=J*Real.sqrt q*tubeEqualEnergyRegimeDecay νmax rmax q μ (l+1)
          (∫ u:TubeEnergyInterval c d,
            ‖∫ v:TubeEnergyInterval a b,
              tubeHighFixedGPacketValueDot (tubeEnergyMeasure z₀ z₁) (tubeBandZCoordDot z₀ z₁)
                high e L Q j l χ ζ FreqMid D E R q η g v u*f v ∂tubeEnergyMeasure a b‖^2
                ∂tubeEnergyMeasure c d)≤M^2*(∫ v,‖f v‖^2 ∂tubeEnergyMeasure a b):=by
  obtain ⟨s,hs,hs1,hSmall⟩:=tube_actual_small_fixedg_geometry_first (e:=e)
    hr hza haa hca hηmax hgmin hG hab hcd hz hsmall hsmall2 hνchart hνfield
    hε hνmax hεa hεc hrmax
  obtain ⟨sM,hsM,hsM1,hMiddle⟩:=tube_middle_actual_fixedg_geometry_first_dot high e
    hηmax hgmin hG hz hab hcd hr hza haa hca hz2 hsmall hsmall2
  let hmax:=min s sM
  refine ⟨hmax,lt_min hs hsM,(min_le_left _ _).trans hs1,?_⟩
  intro Q j L hL hcap χ hχ hχS ζ hζ FreqMid hMid D E hD hE hDS hES
  obtain ⟨Js,hJs,hSmallBound⟩:=hSmall high Q j hL hχ hχS hζ hMid hD hE hz2 hDS hES
  obtain ⟨Km,Jm,hKm,hJm,hMidBound⟩:=hMiddle Q j hL hχ hχS hζ hMid hD hE hDS hES
  obtain ⟨Kl,Jl,hKl,hJl,hLargeBound⟩:=tube_actual_nonstat_temporal_bounds high true e Q ε j hL hχ hχS hζ hMid hD hE
    (show 0<shearB e by unfold shearB;positivity) hr hza haa hca hηmax hgmin hG
    hab hcd hz hDS hES hz2 hsmall hsmall2 hε hνmax hεa hεc hrmax
  let J:=max Js (max Jm Jl)
  have hJ:0≤J:=hJs.trans (le_max_left _ _)
  refine ⟨J,hJ,?_⟩
  intro R q η g hR hq hRet hη hηm hgl hgu hqone hscale l f μ M
  have hR0:0<R:=zero_lt_one.trans_le hR
  have hq0:0<q:=zero_lt_one.trans_le hq
  have hμ:0<μ:=by unfold μ;positivity
  have hESclosed:tsupport E⊆Icc c d×ˢ Icc a b:=hES.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  let K:=tubeEqualEnergyFullRawKernel high e L Q j χ ζ FreqMid D E z₀ z₁ R q η g (l+1)
  let B:=∫ u:TubeEnergyInterval c d,‖∫ v:TubeEnergyInterval a b,
      K u v*f v ∂tubeEnergyMeasure a b‖^2 ∂tubeEnergyMeasure c d
  let N:=∫ v:TubeEnergyInterval a b,‖f v‖^2 ∂tubeEnergyMeasure a b
  have hN:0≤N:=integral_nonneg (fun _=>sq_nonneg _)
  change _≤M^2*N
  simp_rw [tube_equal_energy_fixedg_raw_kernel_eq high e L Q j l χ ζ FreqMid D E hz R q η g]
  change B≤M^2*N
  by_cases hRη:1≤R*η
  · have hS:∀t∉Icc c d,∀w∈Icc a b,K t w=0:=fun t ht w _=>
      tubeEqualEnergyFullRawKernel_zero_output high e L Q j χ ζ FreqMid D E z₀ z₁ R q η g (l+1)
        hESclosed ht w
    by_cases hsml:((l+1:ℕ):ℝ)/μ≤νmax
    · let i:TubeNonstatPhysicalIndex high false ηmax gmin G νmax rmax:=
        ⟨R,q,η,g,l+1,hR,hq,hRet,hRη,hη,hηm,hgl,hgu,hqone,fun _=>hsml,fun h=>by cases h⟩
      have hBound:=hSmallBound i (hscale.trans (min_le_left _ _))
      have hM0:0≤Js*Real.sqrt q*tubeEqualEnergySmallDecay q μ:=by
        unfold tubeEqualEnergySmallDecay
        positivity
      have hB0:=tube_ltwo_to_radial_square_dot hM0 hS hBound f
      have hW:0≤Real.sqrt q*tubeEqualEnergySmallDecay q μ:=by unfold tubeEqualEnergySmallDecay;positivity
      have hB':B≤(Js*(Real.sqrt q*tubeEqualEnergySmallDecay q μ))^2*N:=by
        simpa only [mul_assoc] using hB0
      have h:=tube_fixedg_square_bound_mono hN hJs (le_max_left Js (max Jm Jl)) hW hB'
      simpa only [M,tubeEqualEnergyRegimeDecay,if_pos hsml,mul_assoc] using h
    · by_cases hlarge:μ≤((l+1:ℕ):ℝ) ∧ μ/((l+1:ℕ):ℝ)≤rmax
      · let i:TubeNonstatPhysicalIndex high true ηmax gmin G νmax rmax:=
          ⟨R,q,η,g,l+1,hR,hq,hRet,hRη,hη,hηm,hgl,hgu,hqone,(fun h=>by cases h),fun _=>hlarge⟩
        have hEq:K=tubeNonstatRawTemporalKernel high true e L Q j χ ζ FreqMid D E z₀ z₁ i:=
          tube_equal_energy_large_kernel_exact high e L Q j χ ζ FreqMid D E z₀ z₁ i
        have hBound(u:energy a b):MemLp (applyKernel K u) 2 ∧
            ltwo (applyKernel K u)≤Jl*Real.sqrt q*(q^2/μ)^2*‖u‖:=by
          rw [hEq]
          exact ⟨(hLargeBound i u).1,(hLargeBound i u).2.2⟩
        have hM0:0≤Jl*Real.sqrt q*(q^2/μ)^2:=by positivity
        have hB0:=tube_ltwo_to_radial_square_dot hM0 hS hBound f
        have hW:0≤Real.sqrt q*(q^2/μ)^2:=by positivity
        have hB':B≤(Jl*(Real.sqrt q*(q^2/μ)^2))^2*N:=by simpa only [mul_assoc] using hB0
        have h:=tube_fixedg_square_bound_mono hN hJl
          ((le_max_right Jm Jl).trans (le_max_right Js _)) hW hB'
        simpa only [M,tubeEqualEnergyRegimeDecay,if_neg hsml,if_pos hlarge,mul_assoc] using h
      · have hMidB: B≤(Jm*Real.sqrt q)^2*N:=by
          have h:= (hMidBound hR hq hRet hRη hη hηm hgl hgu hqone
            (hscale.trans (min_le_right _ _)) l f).2
          simpa only [tube_equal_energy_fixedg_raw_kernel_eq high e L Q j l χ ζ FreqMid D E hz R q η g] using h
        have h:=tube_fixedg_square_bound_mono hN hJm
          ((le_max_left Jm Jl).trans (le_max_right Js _)) (Real.sqrt_nonneg q) hMidB
        simpa only [M,tubeEqualEnergyRegimeDecay,if_neg hsml,if_neg hlarge,mul_one] using h
  · have h0:=tubeNonstatBase_eq_zero_of_Reta_le_one high e L Q j χ FreqMid D E
      (q:=q) hζ hL hR0 hη (le_of_not_ge hRη) hgu hcap
    have hK(t w:ℝ):K t w=0:=by
      unfold K tubeEqualEnergyFullRawKernel original tubeEqualEnergyFullAngular
      simp_rw [h0]
      simp
    have hB:B=0:=by unfold B;simp [hK]
    rw [hB]
    exact mul_nonneg (sq_nonneg _) hN

#print axioms tube_equal_energy_middle_ratio
#print axioms tube_equal_energy_angular_thresholds_exist
#print axioms tube_fixedg_square_bound_mono
#print axioms tube_actual_equal_energy_fixedg_geometry_first
end Wigner.Opposing.Tube
