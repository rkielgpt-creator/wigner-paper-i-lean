module
public import WignerOpposingTubeActualHighMaskDot
public import WignerOpposingTubeAffineSliceDot
@[expose] public section

/-! Actual normalized high/intermediate angular amplitudes on the
four free physical variables z,U,V,θ, with the six physical band
parameters fixed. We use the separately checked isometric affine
restriction of the full Fin10 chart; no derivative of q, σ, η or g
is inadvertently counted. The retained mask is the actual original
cutoff expression, not an arbitrary unverified family. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set
open scoped ContDiff

open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)

def tubeFixedScale (σ q η g:ℝ):Fin 6→ℝ:=![σ/q,σ*q,1/q,σ/η,η,g]
def tubeFreeEnergyAngle (z U V θ:ℝ):Fin 4→ℝ:=![z,U,V,θ]
def tubePhysicalChartPoint (σ q η g z U V θ:ℝ):TubeHighJointCoord:=
  Fin.append (tubeFixedScale σ q η g) (tubeFreeEnergyAngle z U V θ)

theorem tubePhysicalChartPoint_eq (σ q η g z U V θ:ℝ):
    tubePhysicalChartPoint σ q η g z U V θ=
      ![σ/q,σ*q,1/q,σ/η,η,g,z,U,V,θ]:=by
  funext i
  fin_cases i <;> first | rfl | simp [tubePhysicalChartPoint,tubeFixedScale,tubeFreeEnergyAngle,Fin.append]

def tubeFixedDressedAmplitude (high:Bool) (e L Q:ℝ) (j:ℕ)
    (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) (W:ℝ→ℝ)
    (σ q η g:ℝ) (y:Fin 4→ℝ):ℂ:=
  highDressedAmplitude e j q χ tubeHighChartP tubeHighChartZ
    (tubeActualHighMask high e L Q ζ FreqMid D E W) tubeHighChartX tubeHighChartY
      (Fin.append (tubeFixedScale σ q η g) y)

theorem tubePhysicalChartPoint_exactP {e σ q η g z t U V θ:ℝ}
    (hg:gamma (shearB e) (q*z) t=η*g):
    tubeHighChartP (tubePhysicalChartPoint σ q η g z U V θ)=
      ((σ/q,σ*q),((1/q,gamma (shearB e) (q*z) t),z)):=by
  rw [tubePhysicalChartPoint_eq]
  simp [tubeHighChartP,hg]

/-- All actual physical, retained-mask high Gaussian derivatives
in the four free physical variables. Constants are fixed by the
common compact normalized chart and fixed cutoff functions. -/
theorem tube_fixed_high_dressed_jets (e Q:ℝ) (j n:ℕ)
    {B ηmax gmin G zmin A:ℝ}
    (hη:0≤ηmax) (hgmin:0<gmin) (hG:0≤G) (hzmin:0<zmin) (hA:0<A)
    (hsmall:2*shearB e*(ηmax*G)≤1) (hsmall2:shearB e*(ηmax*G)^2<1)
    {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ) {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E)
    {W:ℝ→ℝ} (hW:ContDiff ℝ ∞ W):
    ∃ C c:ℝ,0<C ∧0<c ∧∀ {R q η g z U V θ t:ℝ},
      1≤R →1≤q →0<η →0<z →z≤2 →
      |t-center (shearB e) (q*z)|≤1/(16*shearB e) →
      gamma (shearB e) (q*z) t=η*g →
      tubePhysicalChartPoint (1/R) q η g z U V θ∈tubeHighChartCompact B ηmax gmin G zmin A →
      ‖iteratedFDeriv ℝ n (tubeFixedDressedAmplitude true e L Q j χ ζ FreqMid D E W (1/R) q η g)
        (tubeFreeEnergyAngle z U V θ)‖≤
        C*q^n*Real.exp (-c*highPolarEnergy q (Real.sqrt U) (Real.sqrt V) θ):=by
  let M:=tubeActualHighMask true e L Q ζ FreqMid D E W
  have hM:ContDiffOn ℝ ∞ M (tubeHighChartOpen e):=
    tubeActualHighMask_smooth true e Q hL hζ hMid hD hE hW
  obtain ⟨C,c,hC,hc,hJ⟩:=tube_high_chart_joint_jets e j n hη hgmin hG hzmin hA hsmall hsmall2 hχ hM
  refine ⟨C,c,hC,hc,?_⟩
  intro R q η g z U V θ t hR hq hη0 hz0 hz2 ht hg hx
  let x:=tubePhysicalChartPoint (1/R) q η g z U V θ
  let f:=highDressedAmplitude e j q χ tubeHighChartP tubeHighChartZ M tubeHighChartX tubeHighChartY
  have hOpen:=tubeHighChartOpen_isOpen e
  have hxU:x∈tubeHighChartOpen e:=
    tubeHighChartCompact_subset_open e B ηmax gmin G zmin A hη hgmin hG hzmin hA hsmall hsmall2 hx
  have hb:0<shearB e:=by unfold shearB;positivity
  have hs:=highDressedScalar_smooth e j (U:=tubeHighChartOpen e) hχ tubeHighChartP_smooth.contDiffOn
    (fun _ hx=>hx.1) (fun _ hx=>hx.2.1) tubeHighChartZ_smooth.contDiffOn (fun _ hx=>hx.2.2.1) hM
  have hGf:=high_joint_exp_smooth hb q (U:=tubeHighChartOpen e) tubeHighChartP_smooth.contDiffOn
    (fun _ hx=>hx.2.1) (tubeHighChartX_smooth e) (tubeHighChartY_smooth e)
  have hF:ContDiffAt ℝ ∞ f x:=((hs.mul hGf) x hxU).contDiffAt (hOpen.mem_nhds hxU)
  have hslice:=highFin10_affine_slice_allJets_dot
    (tubeFixedScale (1/R) q η g) (x:=tubeFreeEnergyAngle z U V θ) hF
  have hn:=hslice.2 n
  have hP:=tubePhysicalChartPoint_exactP (σ:=1/R) (U:=U) (V:=V) (θ:=θ) hg
  have hj:=hJ hx hR hq hz0 hz2 ht hP
  have hpoint:=tubePhysicalChartPoint_eq (1/R) q η g z U V θ
  change ‖iteratedFDeriv ℝ n (fun y=>f (Fin.append (tubeFixedScale (1/R) q η g) y))
    (tubeFreeEnergyAngle z U V θ)‖≤_
  have h7 : x 7 = U := by unfold x; rw [hpoint]; rfl
  have h8 : x 8 = V := by unfold x; rw [hpoint]; rfl
  have h9 : x 9 = θ := by unfold x; rw [hpoint]; rfl
  unfold x at h7 h8 h9
  rw [h7,h8,h9] at hj
  exact hn.trans hj

/-- Bounded intermediate band, q=1, actual same physical amplitude.
The compact normalized chart gives all fixed derivatives O(1),
as required by p=1 in the author Packet. -/
theorem tube_fixed_intermediate_dressed_jets (e Q:ℝ) (j n:ℕ)
    {B ηmax gmin G zmin A:ℝ}
    (hη:0≤ηmax) (hgmin:0<gmin) (hG:0≤G) (hzmin:0<zmin) (hA:0<A)
    (hsmall:2*shearB e*(ηmax*G)≤1) (hsmall2:shearB e*(ηmax*G)^2<1)
    {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ) {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E)
    {W:ℝ→ℝ} (hW:ContDiff ℝ ∞ W):
    ∃ C:ℝ,0<C ∧∀ {σ η g z U V θ:ℝ},
      tubePhysicalChartPoint σ 1 η g z U V θ∈tubeHighChartCompact B ηmax gmin G zmin A →
      ‖iteratedFDeriv ℝ n (tubeFixedDressedAmplitude false e L Q j χ ζ FreqMid D E W σ 1 η g)
        (tubeFreeEnergyAngle z U V θ)‖≤C:=by
  let M:=tubeActualHighMask false e L Q ζ FreqMid D E W
  have hM:ContDiffOn ℝ ∞ M (tubeHighChartOpen e):=
    tubeActualHighMask_smooth false e Q hL hζ hMid hD hE hW
  obtain ⟨C,hC,hJ⟩:=tube_intermediate_chart_jets e j n hη hgmin hG hzmin hA hsmall hsmall2 hχ hM
  refine ⟨C,hC,?_⟩
  intro σ η g z U V θ hx
  let x:=tubePhysicalChartPoint σ 1 η g z U V θ
  let f:=highDressedAmplitude e j 1 χ tubeHighChartP tubeHighChartZ M tubeHighChartX tubeHighChartY
  have hOpen:=tubeHighChartOpen_isOpen e
  have hxU:x∈tubeHighChartOpen e:=
    tubeHighChartCompact_subset_open e B ηmax gmin G zmin A hη hgmin hG hzmin hA hsmall hsmall2 hx
  have hb:0<shearB e:=by unfold shearB;positivity
  have hs:=highDressedScalar_smooth e j (U:=tubeHighChartOpen e) hχ tubeHighChartP_smooth.contDiffOn
    (fun _ hx=>hx.1) (fun _ hx=>hx.2.1) tubeHighChartZ_smooth.contDiffOn (fun _ hx=>hx.2.2.1) hM
  have hGf:=high_joint_exp_smooth hb 1 (U:=tubeHighChartOpen e) tubeHighChartP_smooth.contDiffOn
    (fun _ hx=>hx.2.1) (tubeHighChartX_smooth e) (tubeHighChartY_smooth e)
  have hF:ContDiffAt ℝ ∞ f x:=((hs.mul hGf) x hxU).contDiffAt (hOpen.mem_nhds hxU)
  have hslice:=highFin10_affine_slice_allJets_dot
    (tubeFixedScale σ 1 η g) (x:=tubeFreeEnergyAngle z U V θ) hF
  exact (hslice.2 n).trans (hJ x hx)

#print axioms tubePhysicalChartPoint_eq
#print axioms tubePhysicalChartPoint_exactP
#print axioms tube_fixed_high_dressed_jets
#print axioms tube_fixed_intermediate_dressed_jets
end Wigner.Opposing.Tube
