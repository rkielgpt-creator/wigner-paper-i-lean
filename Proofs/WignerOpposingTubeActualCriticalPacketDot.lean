module
public import WignerOpposingTubeCriticalPacketOfBoundsDot
@[expose] public section

/-! The literal high critical angular packet, from the actual
cutoff-weighted Gaussian with real Morse Jacobian. One constant
works for all R,q,η,g,n-mode; the chirp signed scale is exactly
±R q²η and the temporal scale exactly Rq. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set
open Flandrin.OpposingTemporal.Stationary
open Flandrin.OpposingTemporal.Stationary.Local
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)
open scoped ContDiff Topology

theorem tubeCriticalEnergy_radius_lower (e:ℝ) (χ:ℝ→ℂ) (D E:ℝ×ℝ→ℝ)
    (Ω:TubeCriticalParam→ℝ) {a b c d:ℝ} (ha:0<a) (hc:0<c)
    (hE:tsupport E⊆Ioo c d×ˢ Ioo a b):
    ∀ p∈tubeCriticalParamSupport e χ D E Ω,
      min (Real.sqrt a) (Real.sqrt c)≤Real.sqrt p.2.2.2.1 ∧
      min (Real.sqrt a) (Real.sqrt c)≤Real.sqrt p.2.2.2.2:=by
  intro p hp
  have h:=hE hp.1.2
  exact ⟨(min_le_right _ _).trans (Real.sqrt_le_sqrt h.1.1.le),
    (min_le_left _ _).trans (Real.sqrt_le_sqrt h.2.1.le)⟩

theorem tube_actual_high_critical_packet (e Q:ℝ) (j:ℕ) (positive flip:Bool)
    {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    (hχS:tsupport χ⊆Icc (-1/(16*shearB e)) (1/(16*shearB e)))
    {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ) {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E)
    {a b c d z₀ z₁:ℝ} (ha:0<a) (hc:0<c)
    (hab:a≤b) (hcd:c≤d) (hz:z₀≤z₁) (hz2:z₁≤2)
    (hDS:tsupport D⊆Icc z₀ z₁×ˢ univ)
    (hES:tsupport E⊆Ioo c d×ˢ Ioo a b)
    {Ω:TubeCriticalParam→ℝ} (hΩ:ContDiff ℝ ∞ Ω)
    (hΩC:HasCompactSupport Ω) (hΩD:tsupport Ω⊆tubeCriticalDomain e positive):
    let U:=tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4)
    let v:=tubeCriticalMorseCoord positive flip
    let K':=tubeTriangular v '' (tubeCriticalParamSupport e χ D E Ω×ˢ Icc (-(1/8:ℝ)) (1/8))
    ∃ C':ℝ,0<C' ∧∀ {R q η g:ℝ} (hR:1≤R) (hq:1≤q) (hRet:q^2≤R) (hη:0<η)
      (n:ℕ),
      let μ:=R*q^2*η
      let ν:ℝ:=(n:ℝ)/μ
      let s:=tubeFixedScale (1/R) q η g
      let Lφ:=tubeCriticalSign positive flip*μ
      ∃ (H:TubeCriticalParam×ℝ→ℂ) (M:ℝ),ContDiff ℝ ∞ H ∧Function.support H⊆K' ∧0<M ∧
        (∀ p u,u∉Icc (-M) M→H (p,u)=0) ∧
        (∀ x∈U,H (tubeTriangular v x)*(tubeChartJacobian v x:ℂ)=
          tubeCriticalActualAmplitude true flip e L Q j q χ ζ FreqMid D E Ω x) ∧
        Amplitude a b c d z₀ z₁ C' q
          (tubeFresnelNormalizedAmplitude (tubeCriticalFixedMorseAmplitude s ν H) Lφ) ∧
        Packet a b c d z₀ z₁ C' (R*q) q 1
          (tubeFresnelNormalizedAmplitude (tubeCriticalFixedMorseAmplitude s ν H) Lφ):=by
  intro U v K'
  have hD2:tsupport D⊆Iic (2:ℝ)×ˢ univ:=fun x hx=>
    ⟨(hDS hx).1.2.trans hz2,mem_univ _⟩
  have hAll(k:ℕ):=tube_actual_high_fixed_critical_morse_jets e Q j k positive flip
    hL hχ hχS hζ hMid hD hE hD2 hΩ hΩC hΩD
  choose C cG hC hcG hB using hAll
  obtain ⟨C₀,c₀,hC₀,hc₀,hBound⟩:=tube_finite_uniform_pos_constants C cG hC hcG 11
  let K:=tubeCriticalParamSupport e χ D E Ω
  have hK:IsCompact K:=tubeCriticalParamSupport_compact e positive χ D E Ω hΩC hΩD
  have hKD:K⊆tubeCriticalDomain e positive:=(tubeCriticalParamSupport_subset e χ D E Ω).trans hΩD
  obtain ⟨Jmax,hJpos,hJmax⟩:=tubeCriticalAngleJac_uniform e positive flip hK hKD
  let rmin:=min (Real.sqrt a) (Real.sqrt c)
  have hrmin:0<rmin:=lt_min (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hc)
  let C':=tubeCriticalPacketConstant Jmax rmin c₀ C₀
  refine ⟨C',by dsimp [C',tubeCriticalPacketConstant];positivity,?_⟩
  intro R q η g hR hq hRet hη n μ ν s Lφ
  obtain ⟨H,M,hH,hK',hK'R,hS,hM,hM0,hId⟩:=
    tubeCriticalActualAmplitude_sharpExtension true flip positive e Q q j
      hL hχ hζ hMid hD hE hΩ hΩC hΩD
  have hLφ:Lφ≠0:=by
    dsimp [Lφ,μ]
    rcases tubeCriticalSign_cases positive flip with h|h <;> rw [h] <;>
      exact mul_ne_zero (by norm_num) (by positivity : R*q^2*η≠0)
  have «hλ»:q^3≤R*q:=by
    calc q^3=q^2*q:=by ring
         _≤R*q:=mul_le_mul_of_nonneg_right hRet (by positivity)
  have hJet:∀k≤11,∀x:TubePacketCoord,
      let p:=tubeCriticalPacketParam s ν x
      p∈K→∀ θ∈Icc (tubeCriticalBranch flip p-3/16) (tubeCriticalBranch flip p+3/16),
        ‖iteratedFDeriv ℝ k (tubeCriticalFixedMorseAmplitude s ν H)
          (x,tubeCriticalAngleCoord positive flip p θ)‖≤
          C₀*q^k*Real.exp (-c₀*highPolarEnergy q (Real.sqrt x.2.2) (Real.sqrt x.1) θ):=by
    intro k hk x p hpk θ hθ
    have hj:=hB k hR hq H hH hS hId x (hKD hpk) θ hθ
    apply hj.trans
    have hE0:=tube_highPolarEnergy_nonneg q (Real.sqrt x.2.2) (Real.sqrt x.1) θ
    have hcoeff:C k*q^k≤C₀*q^k:=mul_le_mul_of_nonneg_right (hBound k hk).1 (by positivity)
    have hExp:Real.exp (-cG k*highPolarEnergy q (Real.sqrt x.2.2) (Real.sqrt x.1) θ)≤
        Real.exp (-c₀*highPolarEnergy q (Real.sqrt x.2.2) (Real.sqrt x.1) θ):=by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ hE0
      linarith [(hBound k hk).2]
    exact mul_le_mul hcoeff hExp (Real.exp_nonneg _) (by positivity)
  have hPacket:=tube_actual_critical_packet_of_bound e positive flip χ D E Ω hΩC hΩD
    hab hcd hz hq «hλ» hDS hES hrmin hC₀ hc₀ hJpos
    (tubeCriticalEnergy_radius_lower e χ D E Ω ha hc hES) hJmax s ν H hH hM0 hS hLφ hJet
  exact ⟨H,M,hH,hS,hM,hM0,hId,hPacket.1,hPacket.2⟩

/-- The actual intermediate q=1 packet. On its positive compact energy
support, E₁=2(U+V), so the uniform ordinary joint bound is also a
Gaussian with a fixed (not scale-dependent) constant. -/
theorem tube_actual_intermediate_critical_packet (e Q:ℝ) (j:ℕ) (positive flip:Bool)
    {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ) {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E)
    {a b c d z₀ z₁:ℝ} (ha:0<a) (hc:0<c)
    (hab:a≤b) (hcd:c≤d) (hz:z₀≤z₁)
    (hDS:tsupport D⊆Icc z₀ z₁×ˢ univ)
    (hES:tsupport E⊆Ioo c d×ˢ Ioo a b)
    {Ω:TubeCriticalParam→ℝ} (hΩ:ContDiff ℝ ∞ Ω)
    (hΩC:HasCompactSupport Ω) (hΩD:tsupport Ω⊆tubeCriticalDomain e positive):
    let U:=tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4)
    let v:=tubeCriticalMorseCoord positive flip
    let K':=tubeTriangular v '' (tubeCriticalParamSupport e χ D E Ω×ˢ Icc (-(1/8:ℝ)) (1/8))
    ∃ C':ℝ,0<C' ∧∀ {R η g:ℝ} (hR:1≤R) (hη:0<η) (n:ℕ),
      let μ:=R*η
      let ν:ℝ:=(n:ℝ)/μ
      let s:=tubeFixedScale (1/R) 1 η g
      let Lφ:=tubeCriticalSign positive flip*μ
      ∃ (H:TubeCriticalParam×ℝ→ℂ) (M:ℝ),ContDiff ℝ ∞ H ∧Function.support H⊆K' ∧0<M ∧
        (∀ p u,u∉Icc (-M) M→H (p,u)=0) ∧
        (∀ x∈U,H (tubeTriangular v x)*(tubeChartJacobian v x:ℂ)=
          tubeCriticalActualAmplitude false flip e L Q j 1 χ ζ FreqMid D E Ω x) ∧
        Amplitude a b c d z₀ z₁ C' 1
          (tubeFresnelNormalizedAmplitude (tubeCriticalFixedMorseAmplitude s ν H) Lφ) ∧
        Packet a b c d z₀ z₁ C' R 1 1
          (tubeFresnelNormalizedAmplitude (tubeCriticalFixedMorseAmplitude s ν H) Lφ):=by
  intro U v K'
  have hAll(k:ℕ):=tube_actual_intermediate_fixed_critical_morse_jets e Q j k positive flip
    hL hχ hζ hMid hD hE hΩ hΩC hΩD
  choose C hC hB using hAll
  obtain ⟨A,c₀,hA,hc₀,hBound⟩:=tube_finite_uniform_pos_constants C (fun _=>1) hC
    (fun _=>zero_lt_one) 11
  let C₀:=A*Real.exp (2*(b+d))
  have hC₀:0<C₀:=by dsimp [C₀];positivity
  let K:=tubeCriticalParamSupport e χ D E Ω
  have hK:IsCompact K:=tubeCriticalParamSupport_compact e positive χ D E Ω hΩC hΩD
  have hKD:K⊆tubeCriticalDomain e positive:=(tubeCriticalParamSupport_subset e χ D E Ω).trans hΩD
  obtain ⟨Jmax,hJpos,hJmax⟩:=tubeCriticalAngleJac_uniform e positive flip hK hKD
  let rmin:=min (Real.sqrt a) (Real.sqrt c)
  have hrmin:0<rmin:=lt_min (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hc)
  let C':=tubeCriticalPacketConstant Jmax rmin 1 C₀
  refine ⟨C',by dsimp [C',tubeCriticalPacketConstant];positivity,?_⟩
  intro R η g hR hη n μ ν s Lφ
  obtain ⟨H,M,hH,hK',hK'R,hS,hM,hM0,hId⟩:=
    tubeCriticalActualAmplitude_sharpExtension false flip positive e Q 1 j
      hL hχ hζ hMid hD hE hΩ hΩC hΩD
  have hLφ:Lφ≠0:=by
    dsimp [Lφ,μ]
    rcases tubeCriticalSign_cases positive flip with h|h <;> rw [h] <;>
      exact mul_ne_zero (by norm_num) (by positivity : R*η≠0)
  have «hλ»:(1:ℝ)^3≤R:=by simpa using hR
  have hJet:∀k≤11,∀x:TubePacketCoord,
      let p:=tubeCriticalPacketParam s ν x
      p∈K→∀ θ∈Icc (tubeCriticalBranch flip p-3/16) (tubeCriticalBranch flip p+3/16),
        ‖iteratedFDeriv ℝ k (tubeCriticalFixedMorseAmplitude s ν H)
          (x,tubeCriticalAngleCoord positive flip p θ)‖≤
          C₀*(1:ℝ)^k*Real.exp (-(1:ℝ)*highPolarEnergy 1 (Real.sqrt x.2.2) (Real.sqrt x.1) θ):=by
    intro k hk x p hpk θ hθ
    have hj:=hB k (σ:=1/R) (η:=η) (g:=g) (ν:=ν) H hH hS hId (x,tubeCriticalAngleCoord positive flip p θ)
    have hEbox:=hES hpk.1.2
    change x.2.2∈Ioo c d ∧ x.1∈Ioo a b at hEbox
    have hU:0≤x.2.2:=hc.le.trans hEbox.1.1.le
    have hV:0≤x.1:=ha.le.trans hEbox.2.1.le
    have hEeq:highPolarEnergy 1 (Real.sqrt x.2.2) (Real.sqrt x.1) θ=2*(x.2.2+x.1):=by
      unfold highPolarEnergy
      rw [polar_highP_square,high_polarD_square]
      norm_num
      nlinarith only [Real.sq_sqrt hU,Real.sq_sqrt hV]
    have hEbound:highPolarEnergy 1 (Real.sqrt x.2.2) (Real.sqrt x.1) θ≤2*(b+d):=by
      rw [hEeq]
      linarith [hEbox.1.2,hEbox.2.2]
    calc
      _≤C k:=hj
      _≤A:=(hBound k hk).1
      _≤C₀*(1:ℝ)^k*Real.exp (-(1:ℝ)*highPolarEnergy 1 (Real.sqrt x.2.2) (Real.sqrt x.1) θ):=by
        dsimp [C₀]
        rw [one_pow,mul_one,mul_assoc,←Real.exp_add]
        apply le_mul_of_one_le_right hA.le
        apply Real.one_le_exp
        linarith [hEbound]
  have hPacket:=tube_actual_critical_packet_of_bound e positive flip χ D E Ω hΩC hΩD
    hab hcd hz (le_rfl : (1:ℝ)≤1) «hλ» hDS hES hrmin hC₀ zero_lt_one hJpos
    (tubeCriticalEnergy_radius_lower e χ D E Ω ha hc hES) hJmax s ν H hH hM0 hS hLφ hJet
  exact ⟨H,M,hH,hS,hM,hM0,hId,hPacket.1,hPacket.2⟩

#print axioms tubeCriticalEnergy_radius_lower
#print axioms tube_actual_high_critical_packet
#print axioms tube_actual_intermediate_critical_packet
end Wigner.Opposing.Tube
