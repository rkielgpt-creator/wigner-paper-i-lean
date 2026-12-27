module
public import WignerOpposingTubeCriticalNormalizedFresnelDot
@[expose] public section

/-! Actual normalized Fresnel Packet on both signed critical
branches. Constants are chosen once over the finite orders 0..11
(the author's 0..10 amplitude derivative requirement plus one
angular derivative). No dependence on angular mode or chirp scale. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set
open Flandrin.OpposingTemporal.Stationary
open Flandrin.OpposingTemporal.Stationary.Local
open scoped ContDiff Topology

theorem tube_finite_uniform_pos_constants (C c:ℕ→ℝ)
    (hC:∀ n,0<C n) (hc:∀ n,0<c n) (N:ℕ):
    ∃ C₀ c₀:ℝ,0<C₀ ∧0<c₀ ∧∀ n≤N,C n≤C₀ ∧ c₀≤c n:=by
  induction N with
  | zero =>
    refine ⟨C 0,c 0,hC 0,hc 0,?_⟩
    intro n hn
    have he:n=0:=Nat.eq_zero_of_le_zero hn
    subst n
    exact ⟨le_rfl,le_rfl⟩
  | succ N ih =>
    obtain ⟨C₀,c₀,hC₀,hc₀,hB⟩:=ih
    refine ⟨max C₀ (C (N+1)),min c₀ (c (N+1)),by positivity,lt_min hc₀ (hc _),?_⟩
    intro n hn
    by_cases h:n≤N
    · exact ⟨(hB n h).1.trans (le_max_left _ _),(min_le_left _ _).trans (hB n h).2⟩
    · have he:n=N+1:=by omega
      subst n
      exact ⟨le_max_right _ _,min_le_right _ _⟩

theorem tube_highPolarEnergy_nonneg (p r s θ:ℝ):0≤highPolarEnergy p r s θ:=by
  unfold highPolarEnergy
  exact add_nonneg (mul_nonneg (sq_nonneg _) (squareNorm_nonneg _)) (squareNorm_nonneg _)

def tubeCriticalPacketConstant (Jmax rmin c C:ℝ):ℝ:=
  Real.sqrt (2*Real.pi)*
    (Real.sqrt (Jmax*Real.sqrt (Real.pi/(2*c*(4*rmin^2/Real.pi^2))))*C)*
      Real.sqrt (Real.pi*(1+(2*Real.pi)⁻¹^2))

theorem tube_actual_critical_packet_of_bound
    (e:ℝ) (positive flip:Bool) (χ:ℝ→ℂ) (D E:ℝ×ℝ→ℝ) (Ω:TubeCriticalParam→ℝ)
    (hΩC:HasCompactSupport Ω) (hΩD:tsupport Ω⊆tubeCriticalDomain e positive)
    {a b c d z₀ z₁ rmin pscale «λ» C cG Jmax:ℝ}
    (hab:a≤b) (hcd:c≤d) (hz:z₀≤z₁) (hp:1≤pscale) («hλ»:pscale^3≤«λ»)
    (hD:tsupport D⊆Icc z₀ z₁×ˢ univ)
    (hE:tsupport E⊆Ioo c d×ˢ Ioo a b)
    (hrmin:0<rmin) (hC:0<C) (hcG:0<cG) (hJpos:0<Jmax)
    (hRad:∀ p∈tubeCriticalParamSupport e χ D E Ω,
      rmin≤Real.sqrt p.2.2.2.1 ∧rmin≤Real.sqrt p.2.2.2.2)
    (hJmax:∀ p∈tubeCriticalParamSupport e χ D E Ω,
      ∀ θ∈Icc (tubeCriticalBranch flip p-3/16) (tubeCriticalBranch flip p+3/16),
      0<tubeCriticalAngleJac positive flip p θ ∧tubeCriticalAngleJac positive flip p θ≤Jmax)
    (s:Fin 6→ℝ) (ν:ℝ) (H:TubeCriticalParam×ℝ→ℂ) (hH:ContDiff ℝ ∞ H)
    {M:ℝ} (hM:∀ p v,v∉Icc (-M) M→H (p,v)=0)
    (hS:Function.support H⊆tubeTriangular (tubeCriticalMorseCoord positive flip) ''
      (tubeCriticalParamSupport e χ D E Ω×ˢ Icc (-(1/8:ℝ)) (1/8)))
    {L:ℝ} (hL:L≠0)
    (hJet:∀ k≤11,∀ x:TubePacketCoord,
      let p:=tubeCriticalPacketParam s ν x
      p∈tubeCriticalParamSupport e χ D E Ω →
      ∀θ∈Icc (tubeCriticalBranch flip p-3/16) (tubeCriticalBranch flip p+3/16),
        ‖iteratedFDeriv ℝ k (tubeCriticalFixedMorseAmplitude s ν H)
          (x,tubeCriticalAngleCoord positive flip p θ)‖≤
          C*pscale^k*Real.exp (-cG*highPolarEnergy pscale (Real.sqrt x.2.2) (Real.sqrt x.1) θ)):
    let C':=tubeCriticalPacketConstant Jmax rmin cG C
    let F:=tubeFresnelNormalizedAmplitude (tubeCriticalFixedMorseAmplitude s ν H) L
    Amplitude a b c d z₀ z₁ C' pscale F ∧Packet a b c d z₀ z₁ C' «λ» pscale 1 F:=by
  intro C' F
  let K:=tubeCriticalParamSupport e χ D E Ω
  let K0:=K×ˢ Icc (-(1/8:ℝ)) (1/8)
  let v:=tubeCriticalMorseCoord positive flip
  let K':=tubeTriangular v '' K0
  have hK:IsCompact K:=tubeCriticalParamSupport_compact e positive χ D E Ω hΩC hΩD
  have hKD:K⊆tubeCriticalDomain e positive:=(tubeCriticalParamSupport_subset e χ D E Ω).trans hΩD
  have hKU:K0⊆tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4):=
    prod_mono hKD (fun _ hx=>⟨by linarith [hx.1],by linarith [hx.2]⟩)
  have hTri:ContinuousOn (tubeTriangular v) (tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4)):=
    continuousOn_fst.prodMk (tubeCriticalMorseCoord_smooth flip).continuousOn
  have hK':IsCompact K':=(hK.prod isCompact_Icc).image_of_continuousOn (hTri.mono hKU)
  obtain ⟨S,hSc,hSI,hSupp,hFS⟩:=tubeCriticalFixedMorseAmplitude_packetSupport e flip positive s ν
    χ D E Ω hD hE hM hK' hS
  have hF:ContDiff ℝ ∞ (tubeCriticalFixedMorseAmplitude s ν H):=
    (tubeCriticalFixedMorseAmplitude_smooth_jet_le s ν hH).1
  have hfs:=tube_fresnel_normalized_smooth_support (tubeCriticalFixedMorseAmplitude s ν H)
    hF hFS hSc hSupp L
  have hAmp:Amplitude a b c d z₀ z₁ C' pscale F:=by
    refine ⟨by dsimp [C',tubeCriticalPacketConstant];positivity,?_,?_,?_⟩
    · exact hfs.2.trans hSI
    · exact fun x hx=>hfs.1.contDiffAt
    · intro n hn x hx
      have hJet' : ∀ x:TubePacketCoord,
          let p:=tubeCriticalPacketParam s ν x
          p∈K →∀ θ∈Icc (tubeCriticalBranch flip p-3/16) (tubeCriticalBranch flip p+3/16),
          ∀ k:ℕ,k=n∨k=n+1→
          ‖iteratedFDeriv ℝ k (tubeCriticalFixedMorseAmplitude s ν H)
            (x,tubeCriticalAngleCoord positive flip p θ)‖≤
            C*pscale^k*Real.exp (-cG*highPolarEnergy pscale (Real.sqrt x.2.2) (Real.sqrt x.1) θ):=by
        intro x p hpk θ hθ k hk
        exact hJet k (by rcases hk with hk|hk <;> omega) x hpk θ hθ
      change ‖iteratedFDeriv ℝ n (fun y:TubePacketCoord=>
        Real.sqrt |L| • tubeJointChirp (tubeCriticalFixedMorseAmplitude s ν H) L y) x‖≤_
      exact tube_actual_critical_normalized_fresnel_jet e positive flip hK hKD hJpos hJmax
        hrmin hcG hC.le hp s ν H hH hM hS hL n hRad hJet' x
  exact ⟨hAmp,hAmp.packet hab hcd hz hp «hλ» (by norm_num) (by norm_num)⟩

#print axioms tube_finite_uniform_pos_constants
#print axioms tube_highPolarEnergy_nonneg
#print axioms tube_actual_critical_packet_of_bound
end Wigner.Opposing.Tube
