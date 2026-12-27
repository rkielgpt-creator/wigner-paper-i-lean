module
public import WignerOpposingTubeCriticalMorseCollarDot
@[expose] public section

/-! Actual positive physical time and fixed-scale angular jets for
the true Morse extension. The physical t is reconstructed exactly
from gamma=ηg, not asserted as a possible phase parameter. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set
open scoped ContDiff Topology

theorem tubeCriticalActualPositiveTime {e R q η g:ℝ} {positive:Bool}
    (p:TubeCriticalParam) (hp:p∈tubeCriticalDomain e positive)
    (hScale:p.1=tubeFixedScale (1/R) q η g) (hq:0<q):
    0<p.2.2.1 ∧ ∃ t:ℝ,0<t ∧ gamma (shearB e) (q*p.2.2.1) t=η*g:=by
  let b:=shearB e
  let z:=p.2.2.1
  have hb:0<b:=by dsimp [b,shearB];positivity
  have hP:tubeHighChartP (tubeCriticalRawPoint p 0)=
      (((1/R)/q,(1/R)*q),((1/q,η*g),z)):=by
    simp [tubeCriticalRawPoint_coordinates,tubeHighChartP,hScale,tubeFixedScale,z]
  have hBand:(tubeHighChartP (tubeCriticalRawPoint p 0)).2∈normalizedDomain b:=hp.1.2.1
  rw [hP] at hBand
  have hz:0<z:=hBand.1
  have hRad:0<highRad b ((1/q,η*g),z):=hBand.2.2.2.1
  let t:=2*q*Real.sqrt (highRad b ((1/q,η*g),z))
  have ht:0<t:=by dsimp [t];positivity
  refine ⟨hz,t,ht,?_⟩
  have ht2:t^2/4=q^2*highRad b ((1/q,η*g),z):=calc
    _=q^2*(Real.sqrt (highRad b ((1/q,η*g),z)))^2:=by dsimp [t];ring
    _=_:=by rw [Real.sq_sqrt hRad.le]
  change gamma b (q*z) t=η*g
  unfold gamma
  rw [ht2]
  unfold highRad
  dsimp
  field_simp [hq.ne',hb.ne',hz.ne'] <;> ring

theorem tube_actual_high_fixed_critical_morse_jets (e Q:ℝ) (j n:ℕ) (positive flip:Bool)
    {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    (hχS:tsupport χ⊆Icc (-1/(16*shearB e)) (1/(16*shearB e)))
    {ζ:ℝ→ℝ} (hζ:Flandrin.OpposingTemporal.Stationary.Low.LowPlateauDot ζ)
    {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E)
    (hDS:tsupport D⊆Iic (2:ℝ)×ˢ univ)
    {Ω:TubeCriticalParam→ℝ} (hΩ:ContDiff ℝ ∞ Ω)
    (hΩC:HasCompactSupport Ω) (hΩD:tsupport Ω⊆tubeCriticalDomain e positive):
    let U:=tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4)
    let v:=tubeCriticalMorseCoord positive flip
    let K:=tubeCriticalParamSupport e χ D E Ω×ˢ Icc (-(1/8:ℝ)) (1/8)
    let K':=tubeTriangular v '' K
    ∃ C c:ℝ,0<C ∧0<c ∧∀ {R₀ q η g ν:ℝ} (hR₀:1≤R₀) (hq:1≤q)
      (H:TubeCriticalParam×ℝ→ℂ),ContDiff ℝ ∞ H →Function.support H⊆K' →
      (∀y∈U,H (tubeTriangular v y)*(tubeChartJacobian v y:ℂ)=
        tubeCriticalActualAmplitude true flip e L Q j q χ ζ FreqMid D E Ω y) →
      ∀ x:TubePacketCoord,
        let p:=tubeCriticalPacketParam (tubeFixedScale (1/R₀) q η g) ν x
        p∈tubeCriticalDomain e positive →
        ∀ θ∈Icc (tubeCriticalBranch flip p-3/16) (tubeCriticalBranch flip p+3/16),
        ‖iteratedFDeriv ℝ n (tubeCriticalFixedMorseAmplitude
          (tubeFixedScale (1/R₀) q η g) ν H) (x,tubeCriticalAngleCoord positive flip p θ)‖≤
          C*q^n*Real.exp (-c*highPolarEnergy q (Real.sqrt x.2.2) (Real.sqrt x.1) θ):=by
  intro U v K K'
  obtain ⟨C,c,hC,hc,hJ⟩:=tube_actual_high_critical_morse_jets e Q j n positive flip
    hL hχ hχS hζ hMid hD hE hDS hΩ hΩC hΩD
  refine ⟨C,c,hC,hc,?_⟩
  intro R₀ q η g ν hR₀ hq H hH hs hId x p hp θ hθ
  let s:=tubeFixedScale (1/R₀) q η g
  have hScale:p.1=s:=rfl
  obtain ⟨hz,t,ht,hγ⟩:=tubeCriticalActualPositiveTime p hp hScale (zero_lt_one.trans_le hq)
  let u:=θ-tubeCriticalBranch flip p
  have hpU:(p,u)∈U:=tubeCritical_collar_inside hp hθ
  have hJet:=hJ hR₀ hq H hH hs hId p u hpU hScale hz ht hγ
  have hsJ:‖iteratedFDeriv ℝ n (tubeCriticalFixedMorseAmplitude s ν H)
      (x,tubeCriticalAngleCoord positive flip p θ)‖≤
      ‖iteratedFDeriv ℝ n H (tubeCriticalSliceAttach s ν
        (x,tubeCriticalAngleCoord positive flip p θ))‖:=
    (tubeCriticalFixedMorseAmplitude_smooth_jet_le s ν hH).2 n _
  have hA:tubeCriticalSliceAttach s ν (x,tubeCriticalAngleCoord positive flip p θ)=
      tubeTriangular v (p,u):=rfl
  have hθ':tubeCriticalBranch flip p+u=θ:=by dsimp [u];ring
  rw [hA] at hsJ
  refine hsJ.trans ?_
  simpa only [hθ',show p.2.2.2.1=x.2.2 from rfl,show p.2.2.2.2=x.1 from rfl] using hJet

theorem tube_actual_intermediate_fixed_critical_morse_jets (e Q:ℝ) (j n:ℕ) (positive flip:Bool)
    {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    {ζ:ℝ→ℝ} (hζ:Flandrin.OpposingTemporal.Stationary.Low.LowPlateauDot ζ)
    {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E)
    {Ω:TubeCriticalParam→ℝ} (hΩ:ContDiff ℝ ∞ Ω)
    (hΩC:HasCompactSupport Ω) (hΩD:tsupport Ω⊆tubeCriticalDomain e positive):
    let U:=tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4)
    let v:=tubeCriticalMorseCoord positive flip
    let K:=tubeCriticalParamSupport e χ D E Ω×ˢ Icc (-(1/8:ℝ)) (1/8)
    let K':=tubeTriangular v '' K
    ∃ C:ℝ,0<C ∧∀ {σ η g ν:ℝ} (H:TubeCriticalParam×ℝ→ℂ),
      ContDiff ℝ ∞ H →Function.support H⊆K' →
      (∀y∈U,H (tubeTriangular v y)*(tubeChartJacobian v y:ℂ)=
        tubeCriticalActualAmplitude false flip e L Q j 1 χ ζ FreqMid D E Ω y) →
      ∀ x:TubePacketCoord×ℝ,
        ‖iteratedFDeriv ℝ n (tubeCriticalFixedMorseAmplitude
          (tubeFixedScale σ 1 η g) ν H) x‖≤C:=by
  intro U v K K'
  obtain ⟨C,hC,hJ⟩:=tube_actual_intermediate_critical_morse_jets e Q j n positive flip
    hL hχ hζ hMid hD hE hΩ hΩC hΩD
  refine ⟨C,hC,?_⟩
  intro σ η g ν H hH hs hId x
  exact ((tubeCriticalFixedMorseAmplitude_smooth_jet_le (tubeFixedScale σ 1 η g) ν hH).2 n x).trans
    (hJ H hH hs hId _)

#print axioms tubeCriticalActualPositiveTime
#print axioms tube_actual_high_fixed_critical_morse_jets
#print axioms tube_actual_intermediate_fixed_critical_morse_jets
end Wigner.Opposing.Tube
