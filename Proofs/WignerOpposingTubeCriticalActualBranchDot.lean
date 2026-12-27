module
public import WignerOpposingTubeActualCriticalChartDot
public import WignerOpposingTubeActualHighMaskDot
public import WignerOpposingTubeAngularPartitionDot
public import WignerOpposingTubeCompactCriticalBumpDot
public import WignerOpposingTubeFixedDressedDot
@[expose] public section

/-! The actual original angular partition applied to the physical
normalized Gaussian at θ=c+u, with a common compact parameter cutoff
equal to one on a neighborhood of the retained physical compact set.
This gives the actual compact critical-chart amplitude and support
needed for the global inverse-Morse zero extension. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set Filter
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)
open scoped ContDiff

def tubeCriticalPartitionWeight (flip:Bool) (p:TubeCriticalParam×ℝ):ℝ:=
  if flip then tubeAngularMaskPiDot (tubeCriticalAmpParam p.1) p.1.2.1
    (tubeCriticalBranch flip p.1+p.2)
  else tubeAngularMask0Dot (tubeCriticalAmpParam p.1) p.1.2.1
    (tubeCriticalBranch flip p.1+p.2)

theorem tubeCriticalPartitionWeight_smooth {e:ℝ} {positive:Bool} (flip:Bool):
    ContDiffOn ℝ ∞ (tubeCriticalPartitionWeight flip)
      (tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4)):=by
  intro x hx
  have hA:=tubeCriticalAmpParam_ne hx.1
  have hν:|x.1.2.1/tubeCriticalAmpParam x.1|<1:=
    hx.1.2.2.trans (by norm_num)
  have hArg:ContDiffAt ℝ ∞
      (fun x:TubeCriticalParam×ℝ=>((tubeCriticalAmpParam x.1,x.1.2.1),
        tubeCriticalBranch flip x.1+x.2)) x:=
    (((tubeCriticalAmpParam_smoothAt hx.1).comp x contDiffAt_fst).prodMk (by fun_prop)).prodMk
      (((tubeCriticalBranch_smoothAt hx.1 flip).comp x contDiffAt_fst).add contDiffAt_snd)
  obtain ⟨h0,hπ,hRest⟩:=tube_angular_partition_smoothAt_dot (θ:=tubeCriticalBranch flip x.1+x.2) hA hν
  cases flip
  · exact (h0.comp x hArg).contDiffWithinAt
  · exact (hπ.comp x hArg).contDiffWithinAt

theorem tubeCriticalPartitionWeight_offset_support {e:ℝ} {positive:Bool} (flip:Bool)
    {x:TubeCriticalParam×ℝ}
    (hx:x∈tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4))
    (h:tubeCriticalPartitionWeight flip x≠0):|x.2|≤1/8:=by
  have hν:=hx.1.2.2.le
  have hu:|x.2|≤1/4:=(abs_lt.mpr hx.2).le
  obtain ⟨h0,hπ⟩:=tube_angular_critical_collars_in_shifted_dot hν
  have hθ:tubeCriticalBranch flip x.1+x.2∈Icc (-Real.pi/2) (3*Real.pi/2):=by
    cases flip
    · change -Real.pi/2≤tubeAngularCritical0 (tubeCriticalAmpParam x.1) x.1.2.1+x.2 ∧
        tubeAngularCritical0 (tubeCriticalAmpParam x.1) x.1.2.1+x.2≤3*Real.pi/2
      constructor <;> linarith [(abs_le.mp hu).1,(abs_le.mp hu).2,h0.1,h0.2]
    · change -Real.pi/2≤tubeAngularCriticalPi (tubeCriticalAmpParam x.1) x.1.2.1+x.2 ∧
        tubeAngularCriticalPi (tubeCriticalAmpParam x.1) x.1.2.1+x.2≤3*Real.pi/2
      constructor <;> linarith [(abs_le.mp hu).1,(abs_le.mp hu).2,hπ.1,hπ.2]
  rw [neg_div] at hθ
  obtain ⟨hs0,hsπ⟩:=tube_angular_partition_critical_support_dot hν hθ
  cases flip
  · have h0':=hs0 h
    simpa [tubeCriticalBranch,add_sub_cancel_left] using h0'
  · have hπ':=hsπ h
    simpa [tubeCriticalBranch,add_sub_cancel_left] using hπ'

/-- The compact joint Ω is auxiliary, independent of q; it is one
on a neighborhood of all actual retained physical parameters.
The energy-dependent angular mask is added once, not represented
by a fixed one-variable W(θ). -/
def tubeCriticalActualMask (high flip:Bool) (e L Q:ℝ)
    (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) (Ω:TubeCriticalParam→ℝ)
    (x:TubeCriticalParam×ℝ):ℂ:=
  Ω x.1 • (tubeActualHighMask high e L Q ζ FreqMid D E (fun _=>1)
    (tubeCriticalPhysicalPoint flip x)*(tubeCriticalPartitionWeight flip x:ℂ))

theorem tubeCriticalActualMask_smooth (high flip positive:Bool) (e Q:ℝ)
    {L:ℝ} (hL:0<L) {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ)
    {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E)
    {Ω:TubeCriticalParam→ℝ} (hΩ:ContDiff ℝ ∞ Ω):
    ContDiffOn ℝ ∞ (tubeCriticalActualMask high flip e L Q ζ FreqMid D E Ω)
      (tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4)):=by
  have hMask0:=tubeActualHighMask_smooth high e Q hL hζ hMid hD hE
    (show ContDiff ℝ ∞ (fun _ :ℝ=>(1:ℝ)) from contDiff_const)
  have hMask:=hMask0.comp (tubeCriticalPhysicalPoint_smooth (e:=e) (positive:=positive) flip)
    (tubeCriticalPhysicalPoint_mapsTo (e:=e) (positive:=positive) flip)
  have hW:=Complex.ofRealCLM.contDiff.comp_contDiffOn
    (tubeCriticalPartitionWeight_smooth (e:=e) (positive:=positive) flip)
  have hΩ' : ContDiffOn ℝ ∞ (fun x : TubeCriticalParam × ℝ => Ω x.1) (tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4)) :=(hΩ.comp contDiff_fst).contDiffOn
  exact hΩ'.fun_smul (hMask.mul hW)

def tubeCriticalActualP (flip:Bool):TubeCriticalParam×ℝ→HighResidualPoint :=
  tubeHighChartP∘tubeCriticalPhysicalPoint flip
def tubeCriticalActualZ (flip:Bool):TubeCriticalParam×ℝ→TubeMixData :=
  tubeHighChartZ∘tubeCriticalPhysicalPoint flip
def tubeCriticalActualX (flip:Bool):TubeCriticalParam×ℝ→Fin 4→ℝ :=
  tubeHighChartX∘tubeCriticalPhysicalPoint flip
def tubeCriticalActualY (flip:Bool):TubeCriticalParam×ℝ→Fin 4→ℝ :=
  tubeHighChartY∘tubeCriticalPhysicalPoint flip

def tubeCriticalActualAmplitude (high flip:Bool) (e L Q:ℝ) (j:ℕ) (q:ℝ) (χ:ℝ→ℂ)
    (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) (Ω:TubeCriticalParam→ℝ):
    TubeCriticalParam×ℝ→ℂ:=
  highDressedAmplitude e j q χ (tubeCriticalActualP flip) (tubeCriticalActualZ flip)
    (tubeCriticalActualMask high flip e L Q ζ FreqMid D E Ω)
    (tubeCriticalActualX flip) (tubeCriticalActualY flip)

theorem tubeCriticalActualAmplitude_smooth (high flip positive:Bool) (e Q q:ℝ)
    (j:ℕ) {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ)
    {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E)
    {Ω:TubeCriticalParam→ℝ} (hΩ:ContDiff ℝ ∞ Ω):
    ContDiffOn ℝ ∞ (tubeCriticalActualAmplitude high flip e L Q j q χ ζ FreqMid D E Ω)
      (tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4)):=by
  let U:=tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4)
  have hC:ContDiffOn ℝ ∞ (tubeCriticalPhysicalPoint flip) U:=tubeCriticalPhysicalPoint_smooth flip
  have hMap:MapsTo (tubeCriticalPhysicalPoint flip) U (tubeHighChartOpen e):=tubeCriticalPhysicalPoint_mapsTo flip
  have hP:ContDiffOn ℝ ∞ (tubeCriticalActualP flip) U:=tubeHighChartP_smooth.comp_contDiffOn hC
  have hZ:ContDiffOn ℝ ∞ (tubeCriticalActualZ flip) U:=tubeHighChartZ_smooth.comp_contDiffOn hC
  have hPS:MapsTo (tubeCriticalActualP flip) U (tubeHighScalarDomain e):=fun x hx=>(hMap hx).1
  have hPR:MapsTo (tubeCriticalActualP flip) U (highResidualDomain (shearB e)):=fun x hx=>(hMap hx).2.1
  have hZD:MapsTo (tubeCriticalActualZ flip) U tubeMixedDomain:=fun x hx=>(hMap hx).2.2.1
  have hX(i:Fin 4):ContDiffOn ℝ ∞ (fun x=>tubeCriticalActualX flip x i) U:=
    (tubeHighChartX_smooth e i).comp hC hMap
  have hY(i:Fin 4):ContDiffOn ℝ ∞ (fun x=>tubeCriticalActualY flip x i) U:=
    (tubeHighChartY_smooth e i).comp hC hMap
  have hM:=tubeCriticalActualMask_smooth high flip positive e Q hL hζ hMid hD hE hΩ
  have hs:=highDressedScalar_smooth e j hχ hP hPS hPR hZ hZD hM
  have hb:0<shearB e:=by unfold shearB;positivity
  have he:=high_joint_exp_smooth hb q hP hPR hX hY
  exact hs.mul he

/-- The actual normalized critical amplitude agrees exactly on the
physical parameter neighborhood with the original fixed-scale
amplitude times the literal energy-dependent branch mask. -/
theorem tubeCriticalActualAmplitude_matches_fixed (high flip:Bool) (e L Q:ℝ)
    (j:ℕ) (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) (Ω:TubeCriticalParam→ℝ)
    (σ q η g:ℝ) (p:TubeCriticalParam) (u:ℝ)
    (hp:p.1=tubeFixedScale σ q η g) (hΩ:Ω p=1):
    tubeCriticalActualAmplitude high flip e L Q j q χ ζ FreqMid D E Ω (p,u)=
      tubeFixedDressedAmplitude high e L Q j χ ζ FreqMid D E (fun _=>1) σ q η g
        (tubeFreeEnergyAngle p.2.2.1 p.2.2.2.1 p.2.2.2.2 (tubeCriticalBranch flip p+u))*
          (tubeCriticalPartitionWeight flip (p,u):ℂ):=by
  have hPoint:tubeCriticalPhysicalPoint flip (p,u)=
      Fin.append (tubeFixedScale σ q η g)
        (tubeFreeEnergyAngle p.2.2.1 p.2.2.2.1 p.2.2.2.2 (tubeCriticalBranch flip p+u)):=by
    simp [tubeCriticalPhysicalPoint,tubeCriticalRawPoint,tubeFreeEnergyAngle,hp]
  unfold tubeCriticalActualAmplitude tubeFixedDressedAmplitude highDressedAmplitude highDressedScalar
    tubeCriticalActualP tubeCriticalActualZ tubeCriticalActualX tubeCriticalActualY tubeCriticalActualMask
  simp only [Function.comp_apply,hΩ,one_smul, hPoint]
  ring

theorem tubeCriticalActualAmplitude_zero_outside (high flip positive:Bool)
    (e L Q q:ℝ) (j:ℕ) (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) (Ω:TubeCriticalParam→ℝ)
    {x:TubeCriticalParam×ℝ}
    (hx:x∈tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4))
    (hn:x∉tsupport Ω×ˢ Icc (-(1/8:ℝ)) (1/8)):
    tubeCriticalActualAmplitude high flip e L Q j q χ ζ FreqMid D E Ω x=0:=by
  have hM:tubeCriticalActualMask high flip e L Q ζ FreqMid D E Ω x=0:=by
    by_cases hP:x.1∈tsupport Ω
    · have hu:x.2∉Icc (-(1/8:ℝ)) (1/8):=fun hu=>hn ⟨hP,hu⟩
      have hw:tubeCriticalPartitionWeight flip x=0:=by
        by_contra hw
        exact hu (abs_le.mp (tubeCriticalPartitionWeight_offset_support flip hx hw))
      unfold tubeCriticalActualMask
      simp [hw]
    · have hΩ:Ω x.1=0:=by
        by_contra h
        exact hP (subset_tsupport _ h)
      unfold tubeCriticalActualMask
      simp [hΩ]
  unfold tubeCriticalActualAmplitude highDressedAmplitude highDressedScalar
  rw [hM,mul_zero,zero_mul]

/-- Actual branch amplitude zero extension with compact support
transported by the real angular Morse map. No assumed packet support,
no unmatched critical chart boundary. -/
theorem tubeCriticalActualAmplitude_compactExtension
    (high flip positive:Bool) (e Q q:ℝ) (j:ℕ)
    {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ)
    {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E)
    {Ω:TubeCriticalParam→ℝ} (hΩ:ContDiff ℝ ∞ Ω)
    (hΩC:HasCompactSupport Ω) (hΩD:tsupport Ω⊆tubeCriticalDomain e positive):
    let U:=tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4)
    let v:=tubeCriticalMorseCoord positive flip
    let K:=tsupport Ω×ˢ Icc (-(1/8:ℝ)) (1/8)
    let K':=tubeTriangular v '' K
    let R:=tubeTriangular v '' U
    ∃ (H:TubeCriticalParam×ℝ→ℂ) (M:ℝ),ContDiff ℝ ∞ H ∧ IsCompact K' ∧ K'⊆R ∧
      Function.support H⊆K' ∧ 0<M ∧
      (∀ p w,w∉Icc (-M) M→H (p,w)=0) ∧
      (∀ x∈U,H (tubeTriangular v x)*(tubeChartJacobian v x:ℂ)=
        tubeCriticalActualAmplitude high flip e L Q j q χ ζ FreqMid D E Ω x):=by
  intro U v K K' R
  have hK:IsCompact K:=hΩC.prod isCompact_Icc
  have hKU:K⊆U:=prod_mono hΩD (fun _ hx=>⟨by linarith [hx.1],by linarith [hx.2]⟩)
  have hf:=tubeCriticalActualAmplitude_smooth high flip positive e Q q j hL hχ hζ hMid hD hE hΩ
  exact tubeCriticalMorse_compactExtension e positive flip hK hKU _ hf
    (fun x hx hn=>tubeCriticalActualAmplitude_zero_outside high flip positive e L Q q j χ ζ FreqMid D E Ω hx hn)

#print axioms tubeCriticalPartitionWeight_smooth
#print axioms tubeCriticalPartitionWeight_offset_support
#print axioms tubeCriticalActualMask_smooth
#print axioms tubeCriticalActualAmplitude_smooth
#print axioms tubeCriticalActualAmplitude_matches_fixed
#print axioms tubeCriticalActualAmplitude_zero_outside
#print axioms tubeCriticalActualAmplitude_compactExtension
end Wigner.Opposing.Tube
