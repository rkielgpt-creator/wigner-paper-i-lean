module
public import WignerOpposingTubeActualFixedMorseJetsDot
@[expose] public section

/-! Exact normalized critical Fresnel mixed jets from the actual
compact chart. Apply the native full L² width/Fresnel theorem to the
π-branch and the zero-seam shift theorem to the zero branch. The
support outside the actual projected parameter compact set yields
zero ordinary jets, including derivatives there. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set
open scoped ContDiff Topology

theorem tube_actual_critical_normalized_fresnel_jet (e:ℝ) (positive flip:Bool)
    {K:Set TubeCriticalParam} (hK:IsCompact K) (hKD:K⊆tubeCriticalDomain e positive)
    {Jmax:ℝ} (hJpos:0<Jmax)
    (hJmax:∀ p∈K,∀θ∈Icc (tubeCriticalBranch flip p-3/16) (tubeCriticalBranch flip p+3/16),
      0<tubeCriticalAngleJac positive flip p θ ∧tubeCriticalAngleJac positive flip p θ≤Jmax)
    {a c C pscale:ℝ} (ha:0<a) (hc:0<c) (hC:0≤C) (hp:1≤pscale)
    (s:Fin 6→ℝ) (ν:ℝ) (H:TubeCriticalParam×ℝ→ℂ) (hH:ContDiff ℝ ∞ H)
    {M:ℝ} (hM:∀ p v,v∉Icc (-M) M→H (p,v)=0)
    (hS:Function.support H⊆tubeTriangular (tubeCriticalMorseCoord positive flip) ''
      (K×ˢ Icc (-(1/8:ℝ)) (1/8)))
    {L:ℝ} (hL:L≠0) (n:ℕ)
    (hRad:∀ p∈K,a≤Real.sqrt p.2.2.2.1 ∧ a≤Real.sqrt p.2.2.2.2)
    (hJet:∀ x:TubePacketCoord,
      let p:=tubeCriticalPacketParam s ν x
      p∈K → ∀θ∈Icc (tubeCriticalBranch flip p-3/16) (tubeCriticalBranch flip p+3/16),
      ∀ k:ℕ,k=n∨k=n+1 →
        ‖iteratedFDeriv ℝ k (tubeCriticalFixedMorseAmplitude s ν H)
          (x,tubeCriticalAngleCoord positive flip p θ)‖≤
          C*pscale^k*Real.exp (-c*highPolarEnergy pscale (Real.sqrt x.2.2) (Real.sqrt x.1) θ)):
    let C':=Real.sqrt (2*Real.pi)*
      (Real.sqrt (Jmax*Real.sqrt (Real.pi/(2*c*(4*a^2/Real.pi^2))))*C)*
        Real.sqrt (Real.pi*(1+(2*Real.pi)⁻¹^2))
    ∀ x:TubePacketCoord,
      ‖iteratedFDeriv ℝ n (fun y:TubePacketCoord=>
        Real.sqrt |L| • tubeJointChirp (tubeCriticalFixedMorseAmplitude s ν H) L y) x‖≤C'*pscale^n:=by
  intro C' x
  let V:=tubeCriticalMorseCoord positive flip
  let K0:=K×ˢ Icc (-(1/8:ℝ)) (1/8)
  let K':=tubeTriangular V '' K0
  let S:=tubeCriticalSliceAttach s ν ⁻¹' K'
  let Kx:=Prod.fst '' S
  let F:=tubeCriticalFixedMorseAmplitude s ν H
  have hK0:IsCompact K0:=hK.prod isCompact_Icc
  have hKU:K0⊆tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4):=
    prod_mono hKD (fun _ hx=>⟨by linarith [hx.1],by linarith [hx.2]⟩)
  have hTri:ContinuousOn (tubeTriangular V) (tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4)):=
    continuousOn_fst.prodMk (tubeCriticalMorseCoord_smooth flip).continuousOn
  have hK':IsCompact K':=hK0.image_of_continuousOn (hTri.mono hKU)
  have hSupp:Function.support F⊆S:=(subset_tsupport _).trans
    (tubeCriticalFixedMorseAmplitude_support s ν hK' hS).2
  have hSc:IsCompact S:=(tubeCriticalFixedMorseAmplitude_support s ν hK' hS).1
  have hKx:IsCompact Kx:=hSc.image continuous_fst
  have hFS:∀x v,v∉Icc (-M) M→F (x,v)=0:=fun x v hv=>
    hM (tubeCriticalPacketParam s ν x) v hv
  have hFK:Function.support F⊆Kx×ˢ Icc (-M) M:=by
    intro y hy
    refine ⟨⟨y,hSupp hy,rfl⟩,?_⟩
    by_contra hh
    exact hy (hFS y.1 y.2 hh)
  have hF:ContDiff ℝ ∞ F:=(tubeCriticalFixedMorseAmplitude_smooth_jet_le s ν hH).1
  have hFresnel:=tube_fresnel_normalized_smooth_support F hF hFS hKx hFK L
  let G:=fun y:TubePacketCoord=>Real.sqrt |L| • tubeJointChirp F L y
  have hG:ContDiff ℝ ∞ G:=hFresnel.1
  have hGS:tsupport G⊆Kx:=hFresnel.2
  let p:=tubeCriticalPacketParam s ν x
  by_cases hpk:p∈K
  · let l:=tubeCriticalBranch flip p-3/16
    let u:=tubeCriticalBranch flip p+3/16
    let φ:=tubeCriticalAngleCoord positive flip p
    let J:=tubeCriticalAngleJac positive flip p
    have hpD:=hKD hpk
    have hOrd:l≤u:=by dsimp [l,u];linarith
    have hφ:∀θ∈uIcc l u,HasDerivAt φ (J θ) θ:=by
      intro θ hθ
      rw [uIcc_of_le hOrd] at hθ
      exact tubeCriticalAngleCoord_hasDerivAt hpD hθ
    have hJ:ContinuousOn J (uIcc l u):=by
      rw [uIcc_of_le hOrd]
      exact tubeCriticalAngleJac_continuousOn hpD
    have hφord:φ l≤φ u:=
      (tubeCriticalAngleCoord_strictMono hpD).monotoneOn
        ⟨le_rfl,hOrd⟩ ⟨hOrd,le_rfl⟩ hOrd
    have hJU:∀θ∈Icc l u,J θ≤Jmax:=fun θ hθ=>(hJmax p hpk θ hθ).2
    have hSect:∀ v,(x,v)∈S→v∈Icc (φ l) (φ u):=fun v hv=>
      (tubeCriticalSliceSection s ν hKD x v hv).2
    have hr:a≤Real.sqrt x.2.2:=(hRad p hpk).1
    have hs:a≤Real.sqrt x.1:=(hRad p hpk).2
    have hJets:∀θ∈Icc l u,∀k:ℕ,k=n∨k=n+1→
        ‖iteratedFDeriv ℝ k F (x,φ θ)‖≤
          C*pscale^k*Real.exp (-c*highPolarEnergy pscale (Real.sqrt x.2.2) (Real.sqrt x.1) θ):=
      hJet x hpk
    let C0:=Real.sqrt (Jmax*Real.sqrt (Real.pi/(2*c*(4*a^2/Real.pi^2))))*C*pscale^n
    have hB:‖iteratedFDeriv ℝ n (tubeJointChirp F L) x‖≤
        Real.sqrt (2*Real.pi/|L|)*(C0*Real.sqrt (Real.pi*(1+(2*Real.pi)⁻¹^2))):=by
      have hRng:=tubeCritical_collar_angle_ranges (flip:=flip) hpD
      cases flip
      · exact high_zero_seam_morse_fresnel F hF hFS n x hp ha hc hC hJpos.le hr hs
          hRng.1 hOrd hRng.2 hL hφ hJ hφord hJU hSc.isClosed hSupp hSect hJets
      · exact high_morse_fresnel_from_joint_jets F hF hFS n x hp ha hc hC hJpos.le hr hs
          hRng.1 hOrd hRng.2 hL hφ hJ hφord hJU hSc.isClosed hSupp hSect hJets
    have hSmooth:=tube_joint_chirp_contDiff F hF hFS L
    have hConst:Real.sqrt |L| *Real.sqrt (2*Real.pi/|L|)=Real.sqrt (2*Real.pi):=by
      rw [←Real.sqrt_mul (abs_nonneg L)]
      congr 1
      field_simp [(abs_pos.mpr hL).ne'] <;> ring
    change ‖iteratedFDeriv ℝ n G x‖≤_
    unfold G
    rw [iteratedFDeriv_const_smul_apply' ((hSmooth.of_le (by simp)).contDiffAt),
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _≤Real.sqrt |L| *(Real.sqrt (2*Real.pi/|L|)*(C0*Real.sqrt (Real.pi*(1+(2*Real.pi)⁻¹^2)))):=
        mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg _)
      _=C'*pscale^n:=by
        rw [show Real.sqrt |L| *(Real.sqrt (2*Real.pi/|L|)*(C0*Real.sqrt (Real.pi*(1+(2*Real.pi)⁻¹^2))))=
          (Real.sqrt |L| *Real.sqrt (2*Real.pi/|L|))*(C0*Real.sqrt (Real.pi*(1+(2*Real.pi)⁻¹^2))) by ring,hConst]
        dsimp [C',C0]
        ring
  · have hx:x∉Kx:=by
      rintro ⟨y,hy,hey⟩
      have hpK: tubeCriticalPacketParam s ν y.1∈K:=
        (tubeCriticalSliceSection s ν hKD y.1 y.2 hy).1
      rw [hey] at hpK
      exact hpk hpK
    have hz:iteratedFDeriv ℝ n G x=0:=by
      by_contra hn
      exact hx (hGS (support_iteratedFDeriv_subset (𝕜:=ℝ) n hn))
    change ‖iteratedFDeriv ℝ n G x‖≤_
    rw [hz,norm_zero]
    dsimp [C']
    positivity

#print axioms tube_actual_critical_normalized_fresnel_jet
end Wigner.Opposing.Tube
