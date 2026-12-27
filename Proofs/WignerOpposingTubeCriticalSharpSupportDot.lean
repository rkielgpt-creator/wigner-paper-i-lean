module
public import WignerOpposingTubeCriticalActualBranchDot
@[expose] public section

/-! Sharp compact support of the actual critical branch, including
the physical time/energy and tube cutoffs, not just the auxiliary
compact neighborhood. This is essential when applying Gaussian width
on a physical retained high-frequency band. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)
open scoped ContDiff Topology

def tubeCriticalTimeDetune (p:TubeCriticalParam):ℝ×ℝ :=
  (p.2.2.1,p.1 5)
def tubeCriticalEnergy (p:TubeCriticalParam):ℝ×ℝ :=
  (p.2.2.2.1,p.2.2.2.2)
def tubeCriticalDetune (e:ℝ) (p:TubeCriticalParam):ℝ :=
  highTubeCoordinate (shearB e) (tubeHighChartP (tubeCriticalRawPoint p 0))

theorem tubeCriticalDetune_independent_angle (e:ℝ) (p:TubeCriticalParam) (θ:ℝ):
    highTubeCoordinate (shearB e) (tubeHighChartP (tubeCriticalRawPoint p θ))=
      tubeCriticalDetune e p:=by
  unfold tubeCriticalDetune
  simp [tubeCriticalRawPoint_coordinates,tubeHighChartP]

theorem tubeCriticalDetune_continuousOn (e:ℝ) (positive:Bool):
    ContinuousOn (tubeCriticalDetune e) (tubeCriticalDomain e positive):=by
  have hraw:ContDiff ℝ ∞ (fun p:TubeCriticalParam=>tubeCriticalRawPoint p 0):=
    tubeCriticalRawPoint_smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun p : TubeCriticalParam => (p,(0:ℝ))))
  have hm:MapsTo (fun p:TubeCriticalParam=>tubeCriticalRawPoint p 0)
      (tubeCriticalDomain e positive) (tubeHighChartOpen e):=fun p hp=>hp.1
  have h₁:ContDiffOn ℝ ∞ (fun p:TubeCriticalParam=>tubeCriticalRawPoint p 0 4)
      (tubeCriticalDomain e positive):=
    ((contDiff_apply ℝ (fun _ : Fin 10 => ℝ) 4).comp hraw).contDiffOn
  have h₂ := (tubeHighDetuneUnit_smooth e).comp hraw.contDiffOn hm
  apply (h₁.mul h₂).continuousOn.congr
  intro p hp
  exact tubeHighDetuneUnit_exact e (tubeCriticalRawPoint p 0)

def tubeCriticalParamSupport (e:ℝ) (χ:ℝ→ℂ) (D E:ℝ×ℝ→ℝ)
    (Ω:TubeCriticalParam→ℝ):Set TubeCriticalParam :=
  tsupport Ω ∩ (tubeCriticalTimeDetune ⁻¹' tsupport D) ∩
    (tubeCriticalEnergy ⁻¹' tsupport E) ∩
    (tubeCriticalDetune e ⁻¹' tsupport χ)

theorem tubeCriticalParamSupport_subset (e:ℝ) (χ:ℝ→ℂ) (D E:ℝ×ℝ→ℝ)
    (Ω:TubeCriticalParam→ℝ):
    tubeCriticalParamSupport e χ D E Ω⊆tsupport Ω :=fun _ hx=>hx.1.1.1

theorem tubeCriticalParamSupport_compact (e:ℝ) (positive:Bool) (χ:ℝ→ℂ)
    (D E:ℝ×ℝ→ℝ) (Ω:TubeCriticalParam→ℝ)
    (hΩC:HasCompactSupport Ω) (hΩD:tsupport Ω⊆tubeCriticalDomain e positive):
    IsCompact (tubeCriticalParamSupport e χ D E Ω):=by
  let S: Set TubeCriticalParam:=tsupport Ω
  have hSC:IsCompact S:=hΩC
  letI : CompactSpace S:=isCompact_iff_compactSpace.mp hSC
  let T: Set S:=
    (fun p:S=>tubeCriticalTimeDetune p.1) ⁻¹' tsupport D ∩
    (fun p:S=>tubeCriticalEnergy p.1) ⁻¹' tsupport E ∩
    (fun p:S=>tubeCriticalDetune e p.1) ⁻¹' tsupport χ
  have hd:Continuous (fun p:S=>tubeCriticalTimeDetune p.1):=by
    unfold tubeCriticalTimeDetune
    fun_prop
  have he:Continuous (fun p:S=>tubeCriticalEnergy p.1):=by
    unfold tubeCriticalEnergy
    fun_prop
  have hc:Continuous (fun p:S=>tubeCriticalDetune e p.1):=
    continuousOn_iff_continuous_restrict.mp
      ((tubeCriticalDetune_continuousOn e positive).mono hΩD)
  have hT:IsClosed T:=(( (isClosed_tsupport D).preimage hd).inter
    ((isClosed_tsupport E).preimage he)).inter ((isClosed_tsupport χ).preimage hc)
  have hi:IsCompact (Subtype.val '' T):=hT.isCompact.image continuous_subtype_val
  convert hi using 1
  ext p
  constructor
  · intro h
    exact ⟨⟨p,h.1.1.1⟩,⟨⟨h.1.1.2,h.1.2⟩,h.2⟩,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨⟨p.property,hp.1.1⟩,hp.1.2⟩,hp.2⟩

theorem tubeCriticalActualAmplitude_zero_sharp_outside (high flip positive:Bool)
    (e L Q q:ℝ) (j:ℕ) (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ)
    (D E:ℝ×ℝ→ℝ) (Ω:TubeCriticalParam→ℝ) {x:TubeCriticalParam×ℝ}
    (hx:x∈tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4))
    (hn:x∉tubeCriticalParamSupport e χ D E Ω×ˢ Icc (-(1/8:ℝ)) (1/8)):
    tubeCriticalActualAmplitude high flip e L Q j q χ ζ FreqMid D E Ω x=0:=by
  by_cases h: x∈tsupport Ω×ˢ Icc (-(1/8:ℝ)) (1/8)
  · have hn':x.1∉tubeCriticalParamSupport e χ D E Ω:=fun hp=>hn ⟨hp,h.2⟩
    have hCases:tubeCriticalTimeDetune x.1∉tsupport D ∨
        tubeCriticalEnergy x.1∉tsupport E ∨ tubeCriticalDetune e x.1∉tsupport χ:=by
      by_contra! hh
      exact hn' ⟨⟨⟨h.1,hh.1⟩,hh.2.1⟩,hh.2.2⟩
    have hDcoord:(tubeCriticalPhysicalPoint flip x 6,tubeCriticalPhysicalPoint flip x 5)=
        tubeCriticalTimeDetune x.1:=by
      simp [tubeCriticalPhysicalPoint,tubeCriticalRawPoint_coordinates,tubeCriticalTimeDetune]
    have hEcoord:(tubeCriticalPhysicalPoint flip x 7,tubeCriticalPhysicalPoint flip x 8)=
        tubeCriticalEnergy x.1:=by
      simp [tubeCriticalPhysicalPoint,tubeCriticalRawPoint_coordinates,tubeCriticalEnergy]
    have hχeq:highTubeCoordinate (shearB e) (tubeCriticalActualP flip x)=
        tubeCriticalDetune e x.1:=
      tubeCriticalDetune_independent_angle e x.1 _
    rcases hCases with hD|hE|hχ
    · have hd:D (tubeCriticalTimeDetune x.1)=0:=by
        by_contra hh
        exact hD (subset_tsupport _ hh)
      have hM:tubeCriticalActualMask high flip e L Q ζ FreqMid D E Ω x=0:=by
        unfold tubeCriticalActualMask tubeActualHighMask
        simp [hDcoord,hd]
      unfold tubeCriticalActualAmplitude highDressedAmplitude highDressedScalar
      simp [hM]
    · have he:E (tubeCriticalEnergy x.1)=0:=by
        by_contra hh
        exact hE (subset_tsupport _ hh)
      have hM:tubeCriticalActualMask high flip e L Q ζ FreqMid D E Ω x=0:=by
        unfold tubeCriticalActualMask tubeActualHighMask
        simp [hEcoord,he]
      unfold tubeCriticalActualAmplitude highDressedAmplitude highDressedScalar
      simp [hM]
    · have hc:χ (tubeCriticalDetune e x.1)=0:=by
        by_contra hh
        exact hχ (subset_tsupport _ hh)
      unfold tubeCriticalActualAmplitude highDressedAmplitude highDressedScalar
      simp [hχeq,hc]
  · exact tubeCriticalActualAmplitude_zero_outside high flip positive e L Q q j χ ζ FreqMid D E Ω hx h

/-- Same exact original amplitude and one Jacobian, but the compact
support remembers all physical cutoffs. -/
theorem tubeCriticalActualAmplitude_sharpExtension
    (high flip positive:Bool) (e Q q:ℝ) (j:ℕ)
    {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ) {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E)
    {Ω:TubeCriticalParam→ℝ} (hΩ:ContDiff ℝ ∞ Ω)
    (hΩC:HasCompactSupport Ω) (hΩD:tsupport Ω⊆tubeCriticalDomain e positive):
    let U:=tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4)
    let v:=tubeCriticalMorseCoord positive flip
    let K:=tubeCriticalParamSupport e χ D E Ω×ˢ Icc (-(1/8:ℝ)) (1/8)
    let K':=tubeTriangular v '' K
    let R:=tubeTriangular v '' U
    ∃ (H:TubeCriticalParam×ℝ→ℂ) (M:ℝ),ContDiff ℝ ∞ H ∧ IsCompact K' ∧ K'⊆R ∧
      Function.support H⊆K' ∧ 0<M ∧
      (∀ p w,w∉Icc (-M) M→H (p,w)=0) ∧
      (∀ x∈U,H (tubeTriangular v x)*(tubeChartJacobian v x:ℂ)=
        tubeCriticalActualAmplitude high flip e L Q j q χ ζ FreqMid D E Ω x):=by
  intro U v K K' R
  have hK:IsCompact K:=(tubeCriticalParamSupport_compact e positive χ D E Ω hΩC hΩD).prod isCompact_Icc
  have hKU:K⊆U:=prod_mono ((tubeCriticalParamSupport_subset e χ D E Ω).trans hΩD)
    (fun _ hx=>⟨by linarith [hx.1],by linarith [hx.2]⟩)
  exact tubeCriticalMorse_compactExtension e positive flip hK hKU _
    (tubeCriticalActualAmplitude_smooth high flip positive e Q q j hL hχ hζ hMid hD hE hΩ)
    (fun x hx hn=>tubeCriticalActualAmplitude_zero_sharp_outside high flip positive e L Q q j χ ζ FreqMid D E Ω hx hn)

#print axioms tubeCriticalDetune_independent_angle
#print axioms tubeCriticalDetune_continuousOn
#print axioms tubeCriticalParamSupport_subset
#print axioms tubeCriticalParamSupport_compact
#print axioms tubeCriticalActualAmplitude_zero_sharp_outside
#print axioms tubeCriticalActualAmplitude_sharpExtension
end Wigner.Opposing.Tube
