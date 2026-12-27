module
public import WignerOpposingTubeNonstatPhysicalMixedJetDot
public import WignerOpposingTubeCriticalPacketOfBoundsDot
@[expose] public section

/-! The actual unpartitioned original normalized Gaussian base
has uniform C q^k ordinary free (w,z,t,θ) mixed jets in either
retained high band or q=1 intermediate band. All physical guards
are derived from true compact support and normalized scale bounds,
including χ(t−T0). Outside its support all ordinary jets are zero. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)
open scoped ContDiff Topology

theorem tubeNonstatGamma_small {e η ηmax g G:ℝ}
    (hη:0<η) (hηmax:η≤ηmax) (_hG:0≤G) (hg:|g|≤G)
    (hsmall:2*shearB e*(ηmax*G)≤1)
    (hsmall2:shearB e*(ηmax*G)^2<1):
    2*shearB e*|η*g|≤1 ∧shearB e*(η*g)^2<1:=by
  have hA:|η*g|≤ηmax*G:=by
    rw [abs_mul,abs_of_nonneg hη.le]
    exact mul_le_mul hηmax hg (abs_nonneg _) (hη.le.trans hηmax)
  have hb:0<shearB e:=by unfold shearB;positivity
  have hA2:(η*g)^2≤(ηmax*G)^2:=by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hA 2
  exact ⟨(mul_le_mul_of_nonneg_left hA (by positivity)).trans hsmall,
    (mul_le_mul_of_nonneg_left hA2 hb.le).trans_lt hsmall2⟩

theorem tube_actual_nonstat_base_uniform_jets (high:Bool) (e Q:ℝ) (j k:ℕ)
    {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    (hχS:tsupport χ⊆Icc (-1/(16*shearB e)) (1/(16*shearB e)))
    {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ) {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E)
    {z₀ z₁ a b c d ηmax gmin G:ℝ}
    (hz₀:0<z₀) (ha:0<a) (hc:0<c) (hη:0≤ηmax) (hgmin:0<gmin) (hG:0≤G)
    (hDS:tsupport D⊆Icc z₀ z₁×ˢ univ) (hES:tsupport E⊆Icc c d×ˢ Icc a b)
    (hz2:high=true→z₁≤2)
    (hsmall:2*shearB e*(ηmax*G)≤1)
    (hsmall2:shearB e*(ηmax*G)^2<1):
    ∃ C:ℝ,0<C ∧∀ {R q η g:ℝ},1≤R→1≤q→q^2≤R→1≤R*η→0<η→η≤ηmax→
      gmin≤|g|→|g|≤G→(high=false→q=1)→
      ∀ y:TubeNonstatFreeCoord×ℝ,y.2∈Icc (0:ℝ) (2*Real.pi) →
        ‖iteratedFDeriv ℝ k (tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/R) q η g) y‖≤C*q^k:=by
  let B:=tubeNonstatChartBound ηmax G z₁ b d
  let A:=min a c
  let M:=tubeActualHighMask high e L Q ζ FreqMid D E (fun _=>1)
  have hA:0<A:=lt_min ha hc
  have hM:=tubeActualHighMask_smooth high e Q hL hζ hMid hD hE
    (show ContDiff ℝ ∞ (fun _ :ℝ=>(1:ℝ)) from contDiff_const)
  obtain ⟨CH,cG,hCH,hcG,hHigh⟩:=tube_high_chart_joint_jets e j k
    (B:=B) hη hgmin hG hz₀ hA hsmall hsmall2 hχ hM
  obtain ⟨CM,hCM,hMidJ⟩:=tube_intermediate_chart_jets e j k
    (B:=B) hη hgmin hG hz₀ hA hsmall hsmall2 hχ hM
  let C:=max CH CM
  have hC:0<C:=hCH.trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro R q η g hR hq hqR hRη hη0 hηmax hg0 hg1 hq1 y hθ
  let F:=tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/R) q η g
  by_cases hy:y∈tsupport F
  · have hσ:0<1/R:=by positivity
    have hg:g≠0:=by intro h;rw [h,abs_zero] at hg0;linarith
    obtain ⟨hγ,hγ2⟩:=tubeNonstatGamma_small hη0 hηmax hG hg1 hsmall hsmall2
    have hS:=tubeNonstatBase_true_tsupport high e L Q j χ ζ FreqMid D E hσ (zero_lt_one.trans_le hq)
      hη0 hg hγ hγ2 hy
    have hyP:=tubeNonstatDESupport_positive hz₀ ha hc hDS hES hS.1
    have hx:=tubeNonstatChartCompact hR hq hqR hη0 hηmax hRη hg0 hg1 hz₀ ha hc hDS hES hS.1 hθ
    have hxO:=tubeHighChartCompact_subset_open e B ηmax gmin G z₀ A hη hgmin hG hz₀ hA
      hsmall hsmall2 hx
    have hJet:=tubeNonstatBase_jet_le_joint high e Q j k hL hχ hζ hMid hD hE hyP hxO
    apply hJet.trans
    cases high
    · have hq' := hq1 rfl
      subst q
      exact (hMidJ _ hx).trans (by simpa only [one_pow,mul_one] using le_max_right CH CM)
    · let z:=y.1.2.1
      let t:=tubeNonstatPhysicalTime e q η g z
      have hz:0<z:=hyP.1
      have hz' : z≤2:= (hDS hS.1.1).1.2.trans (hz2 rfl)
      obtain ⟨ht,hgExact,hdet⟩:=tubeNonstatPhysicalDetune_exact hσ (zero_lt_one.trans_le hq)
        hη0 hg hγ hγ2 hyP
      have hdetBound:|t-center (shearB e) (q*z)|≤1/(16*shearB e):=by
        exact abs_le.mpr (by simpa [tubeNonstatPhysicalDetune,t,z,neg_div] using hχS hS.2)
      have hP:=tubePhysicalChartPoint_exactP (σ:=1/R) (U:=y.1.2.2) (V:=y.1.1) (θ:=y.2) hgExact
      have hB:=hHigh hx hR hq hz hz' hdetBound hP
      have hEnergy:tubePhysicalChartPoint (1/R) q η g z y.1.2.2 y.1.1 y.2=
          ![(1/R)/q,(1/R)*q,1/q,(1/R)/η,η,g,z,y.1.2.2,y.1.1,y.2]:=
        tubePhysicalChartPoint_eq _ _ _ _ _ _ _ _
      rw [hEnergy] at hB ⊢
      apply hB.trans
      have hExp:Real.exp (-cG*highPolarEnergy q (Real.sqrt y.1.2.2) (Real.sqrt y.1.1) y.2)≤1:=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcG.le)
          (tube_highPolarEnergy_nonneg _ _ _ _))
      exact (mul_le_of_le_one_right (by positivity) hExp).trans
        (mul_le_mul_of_nonneg_right (le_max_left CH CM) (by positivity))
  · have hzJ:iteratedFDeriv ℝ k F y=0:=by
      by_contra h
      exact hy (support_iteratedFDeriv_subset (𝕜:=ℝ) k h)
    change ‖iteratedFDeriv ℝ k F y‖≤_
    rw [hzJ,norm_zero]
    positivity

#print axioms tubeNonstatGamma_small
#print axioms tube_actual_nonstat_base_uniform_jets
end Wigner.Opposing.Tube
