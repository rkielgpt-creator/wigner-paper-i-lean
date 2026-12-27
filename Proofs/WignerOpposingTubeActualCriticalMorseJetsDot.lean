module
public import WignerOpposingTubeCriticalFixedSliceDot
@[expose] public section

/-! The actual physical high Gaussian estimate after one-Jacobian
critical Morse transport. Constants are chosen on the common compact
source/image before R,q,η,g,n-mode or physical evaluation. The
actual sharp support supplies the high time and detuning guards.
Intermediate q=1 uses the same chart with ordinary bounded jets. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set Filter
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)
open scoped ContDiff Topology

theorem tubeCriticalPhysicalPoint_exactP {e R q η g t:ℝ} (flip:Bool)
    (p:TubeCriticalParam) (u:ℝ)
    (hp:p.1=tubeFixedScale (1/R) q η g)
    (hg:gamma (shearB e) (q*p.2.2.1) t=η*g):
    tubeCriticalActualP flip (p,u)=
      (((1/R)/q,(1/R)*q),((1/q,gamma (shearB e) (q*p.2.2.1) t),p.2.2.1)):=by
  simp [tubeCriticalActualP,tubeCriticalPhysicalPoint,tubeCriticalRawPoint_coordinates,
    tubeHighChartP,hp,tubeFixedScale,hg]

theorem tubeCriticalPhysicalPoint_exactEnergy (q:ℝ) (flip:Bool)
    (p:TubeCriticalParam) (u:ℝ):
    highEnergy q (tubeCriticalActualX flip (p,u)) (tubeCriticalActualY flip (p,u))=
      highPolarEnergy q (Real.sqrt p.2.2.2.1) (Real.sqrt p.2.2.2.2)
        (tubeCriticalBranch flip p+u):=by
  simp only [tubeCriticalActualX,tubeCriticalActualY,Function.comp_apply,
    tubeHighChartX,tubeHighChartY,tubeCriticalPhysicalPoint,tubeCriticalRawPoint_coordinates]
  simpa using high_energy_polar_exact q (Real.sqrt p.2.2.2.1)
    (Real.sqrt p.2.2.2.2) (tubeCriticalBranch flip p+u)

theorem tubeCriticalPhysicalDetune_exact {e R q η g t:ℝ}
    (p:TubeCriticalParam) (hp:p.1=tubeFixedScale (1/R) q η g)
    (hq:0<q) (hz:0<p.2.2.1) (ht:0<t)
    (hg:gamma (shearB e) (q*p.2.2.1) t=η*g):
    tubeCriticalDetune e p=t-center (shearB e) (q*p.2.2.1):=by
  rw [←tubeCriticalDetune_independent_angle e p (tubeCriticalBranch false p+0)]
  have hp':tubeCriticalActualP false (p,0)=
      (((1/R)/q,(1/R)*q),((1/q,gamma (shearB e) (q*p.2.2.1) t),p.2.2.1)):=
    tubeCriticalPhysicalPoint_exactP false p 0 hp hg
  change highTubeCoordinate (shearB e) (tubeCriticalActualP false (p,0))=_
  rw [hp']
  exact high_tube_coordinate_exact (e:=e) hq hz ht

/-- Entire smooth zero extension H has the same damped ordinary
jets on every physical critical collar as the original Gaussian,
evaluated at the original angle c+u. Off the transported true support,
all these jets are zero. -/
theorem tube_actual_high_critical_morse_jets (e Q:ℝ) (j n:ℕ)
    (positive flip:Bool) {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    (hχS:tsupport χ⊆Icc (-1/(16*shearB e)) (1/(16*shearB e)))
    {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ) {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E)
    (hDS:tsupport D⊆Iic (2:ℝ)×ˢ univ)
    {Ω:TubeCriticalParam→ℝ} (hΩ:ContDiff ℝ ∞ Ω)
    (hΩC:HasCompactSupport Ω) (hΩD:tsupport Ω⊆tubeCriticalDomain e positive):
    let U:=tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4)
    let v:=tubeCriticalMorseCoord positive flip
    let K:=tubeCriticalParamSupport e χ D E Ω×ˢ Icc (-(1/8:ℝ)) (1/8)
    let K':=tubeTriangular v '' K
    ∃ C c:ℝ,0<C ∧0<c ∧
      ∀ {R₀ q η g t:ℝ} (hR₀:1≤R₀) (hq:1≤q) (H:TubeCriticalParam×ℝ→ℂ),
      ContDiff ℝ ∞ H → Function.support H⊆K' →
      (∀x∈U,H (tubeTriangular v x)*(tubeChartJacobian v x:ℂ)=
        tubeCriticalActualAmplitude true flip e L Q j q χ ζ FreqMid D E Ω x) →
      ∀ (p:TubeCriticalParam) (u:ℝ), (p,u)∈U →
        p.1=tubeFixedScale (1/R₀) q η g → 0<p.2.2.1 →0<t →
        gamma (shearB e) (q*p.2.2.1) t=η*g →
        ‖iteratedFDeriv ℝ n H (tubeTriangular v (p,u))‖≤
          C*q^n*Real.exp (-c*highPolarEnergy q (Real.sqrt p.2.2.2.1)
            (Real.sqrt p.2.2.2.2) (tubeCriticalBranch flip p+u)):=by
  intro U v K K'
  let I:=tubeTriangular v '' U
  have hU:IsOpen U:=(tubeCriticalDomain_open e positive).prod isOpen_Ioo
  have hK:IsCompact K:=(tubeCriticalParamSupport_compact e positive χ D E Ω hΩC hΩD).prod isCompact_Icc
  have hKU:K⊆U:=prod_mono ((tubeCriticalParamSupport_subset e χ D E Ω).trans hΩD)
    (fun _ hx=>⟨by linarith [hx.1],by linarith [hx.2]⟩)
  have hv:ContDiffOn ℝ ∞ v U:=tubeCriticalMorseCoord_smooth flip
  have hJ(x:TubeCriticalParam×ℝ)(hx:x∈U):0<tubeChartJacobian v x:=
    (div_pos (Real.sqrt_pos.2 (abs_pos.mpr (tubeCriticalAmpParam_ne hx.1)))
      (by norm_num : (0:ℝ)<2)).trans_le (tubeCriticalMorseCoord_jacobian_positive flip hx)
  obtain ⟨G,hI,hLeft,hRight,hPres,hG⟩:=tubeCriticalMorseCoord_globalInverse e positive flip
  have hTri:ContinuousOn (tubeTriangular v) U:=
    continuousOn_fst.prodMk hv.continuousOn
  have hK' :IsCompact K':=hK.image_of_continuousOn (hTri.mono hKU)
  have hKI:K'⊆I:=image_mono hKU
  let P:=tubeCriticalActualP flip
  let Z:=tubeCriticalActualZ flip
  let X:=tubeCriticalActualX flip
  let Y:=tubeCriticalActualY flip
  let M:=tubeCriticalActualMask true flip e L Q ζ FreqMid D E Ω
  have hC:ContDiffOn ℝ ∞ (tubeCriticalPhysicalPoint flip) U:=tubeCriticalPhysicalPoint_smooth flip
  have hMap:MapsTo (tubeCriticalPhysicalPoint flip) U (tubeHighChartOpen e):=tubeCriticalPhysicalPoint_mapsTo flip
  have hP:ContDiffOn ℝ ∞ P U:=tubeHighChartP_smooth.comp_contDiffOn hC
  have hZ:ContDiffOn ℝ ∞ Z U:=tubeHighChartZ_smooth.comp_contDiffOn hC
  have hPS:MapsTo P U (tubeHighScalarDomain e):=fun x hx=>(hMap hx).1
  have hPR:MapsTo P U (highResidualDomain (shearB e)):=fun x hx=>(hMap hx).2.1
  have hZD:MapsTo Z U tubeMixedDomain:=fun x hx=>(hMap hx).2.2.1
  have hX(i:Fin 4):ContDiffOn ℝ ∞ (fun x=>X x i) U:=(tubeHighChartX_smooth e i).comp hC hMap
  have hY(i:Fin 4):ContDiffOn ℝ ∞ (fun x=>Y x i) U:=(tubeHighChartY_smooth e i).comp hC hMap
  have hM:=tubeCriticalActualMask_smooth true flip positive e Q hL hζ hMid hD hE hΩ
  obtain ⟨C,c,hCpos,hc,hB⟩:=tube_high_morse_pullback_joint_jets e j n hU hI hK' hKI hv hJ hG
    (fun y hy=>(hRight y hy).1) (fun y hy=>(hRight y hy).2)
    hχ hP hPS hPR hZ hZD hM hX hY
  refine ⟨C,c,hCpos,hc,?_⟩
  intro R₀ q η g t hR₀ hq H hH hs hId p u hpu hScale hz ht hg
  let y:=tubeTriangular v (p,u)
  by_cases hy:y∈K'
  · have hG' : G y=(p,u):=hLeft _ hpu
    have hpuK:(p,u)∈K:=by
      obtain ⟨p',hp',heq⟩:=hy
      have he:=congrArg G heq
      rw [hLeft p' (hKU hp'),hG'] at he
      exact he ▸ hp'
    have hDS':tubeCriticalTimeDetune p∈Iic (2:ℝ)×ˢ univ:=hDS hpuK.1.1.1.2
    have hz2:p.2.2.1≤2:=hDS'.1
    have hχS':tubeCriticalDetune e p∈Icc (-1/(16*shearB e)) (1/(16*shearB e)):=
      hχS hpuK.1.2
    have hdet:=tubeCriticalPhysicalDetune_exact p hScale (lt_of_lt_of_le zero_lt_one hq) hz ht hg
    have htube:|t-center (shearB e) (q*p.2.2.1)|≤1/(16*shearB e):=by
      rw [←hdet]
      exact abs_le.mpr (by simpa only [Set.mem_Icc,neg_div,one_div] using hχS')
    have hPact:P (G y)=(((1/R₀)/q,(1/R₀)*q),((1/q,gamma (shearB e) (q*p.2.2.1) t),p.2.2.1)):=by
      rw [hG']
      exact tubeCriticalPhysicalPoint_exactP flip p u hScale hg
    have hBound:=hB H hId hy hR₀ hq hz hz2 htube hPact
    rw [hG'] at hBound
    simpa only [X,Y,tubeCriticalPhysicalPoint_exactEnergy] using hBound
  · have hzs:tsupport H⊆K':=closure_minimal hs hK'.isClosed
    have hzJ:iteratedFDeriv ℝ n H y=0:=by
      by_contra hne
      exact hy (hzs (support_iteratedFDeriv_subset (𝕜:=ℝ) n hne))
    rw [show tubeTriangular v (p,u)=y from rfl,hzJ,norm_zero]
    positivity

/-- Same physical one-Jacobian inverse chart at q=1; every fixed
joint derivative is bounded on the true compact support. -/
theorem tube_actual_intermediate_critical_morse_jets (e Q:ℝ) (j n:ℕ)
    (positive flip:Bool) {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ) {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E)
    {Ω:TubeCriticalParam→ℝ} (hΩ:ContDiff ℝ ∞ Ω)
    (hΩC:HasCompactSupport Ω) (hΩD:tsupport Ω⊆tubeCriticalDomain e positive):
    let U:=tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4)
    let v:=tubeCriticalMorseCoord positive flip
    let K:=tubeCriticalParamSupport e χ D E Ω×ˢ Icc (-(1/8:ℝ)) (1/8)
    let K':=tubeTriangular v '' K
    ∃ C:ℝ,0<C ∧∀ (H:TubeCriticalParam×ℝ→ℂ),ContDiff ℝ ∞ H →
      Function.support H⊆K' →
      (∀x∈U,H (tubeTriangular v x)*(tubeChartJacobian v x:ℂ)=
        tubeCriticalActualAmplitude false flip e L Q j 1 χ ζ FreqMid D E Ω x) →
      ∀y,‖iteratedFDeriv ℝ n H y‖≤C:=by
  intro U v K K'
  let I:=tubeTriangular v '' U
  have hU:IsOpen U:=(tubeCriticalDomain_open e positive).prod isOpen_Ioo
  have hK:IsCompact K:=(tubeCriticalParamSupport_compact e positive χ D E Ω hΩC hΩD).prod isCompact_Icc
  have hKU:K⊆U:=prod_mono ((tubeCriticalParamSupport_subset e χ D E Ω).trans hΩD)
    (fun _ hx=>⟨by linarith [hx.1],by linarith [hx.2]⟩)
  have hv:ContDiffOn ℝ ∞ v U:=tubeCriticalMorseCoord_smooth flip
  have hJ(x:TubeCriticalParam×ℝ)(hx:x∈U):0<tubeChartJacobian v x:=
    (div_pos (Real.sqrt_pos.2 (abs_pos.mpr (tubeCriticalAmpParam_ne hx.1)))
      (by norm_num : (0:ℝ)<2)).trans_le (tubeCriticalMorseCoord_jacobian_positive flip hx)
  obtain ⟨G,hI,hLeft,hRight,hPres,hG⟩:=tubeCriticalMorseCoord_globalInverse e positive flip
  have hTri:ContinuousOn (tubeTriangular v) U:=
    continuousOn_fst.prodMk hv.continuousOn
  have hK' :IsCompact K':=hK.image_of_continuousOn (hTri.mono hKU)
  have hKI:K'⊆I:=image_mono hKU
  let P:=tubeCriticalActualP flip
  let Z:=tubeCriticalActualZ flip
  let X:=tubeCriticalActualX flip
  let Y:=tubeCriticalActualY flip
  let M:=tubeCriticalActualMask false flip e L Q ζ FreqMid D E Ω
  have hC:ContDiffOn ℝ ∞ (tubeCriticalPhysicalPoint flip) U:=tubeCriticalPhysicalPoint_smooth flip
  have hMap:MapsTo (tubeCriticalPhysicalPoint flip) U (tubeHighChartOpen e):=tubeCriticalPhysicalPoint_mapsTo flip
  have hP:ContDiffOn ℝ ∞ P U:=tubeHighChartP_smooth.comp_contDiffOn hC
  have hZ:ContDiffOn ℝ ∞ Z U:=tubeHighChartZ_smooth.comp_contDiffOn hC
  have hPS:MapsTo P U (tubeHighScalarDomain e):=fun x hx=>(hMap hx).1
  have hPR:MapsTo P U (highResidualDomain (shearB e)):=fun x hx=>(hMap hx).2.1
  have hZD:MapsTo Z U tubeMixedDomain:=fun x hx=>(hMap hx).2.2.1
  have hX(i:Fin 4):ContDiffOn ℝ ∞ (fun x=>X x i) U:=(tubeHighChartX_smooth e i).comp hC hMap
  have hY(i:Fin 4):ContDiffOn ℝ ∞ (fun x=>Y x i) U:=(tubeHighChartY_smooth e i).comp hC hMap
  have hM:=tubeCriticalActualMask_smooth false flip positive e Q hL hζ hMid hD hE hΩ
  obtain ⟨C,hCpos,hB⟩:=tube_intermediate_morse_pullback_joint_jets e j n hU hI hK' hKI hv hJ hG
    (fun y hy=>(hRight y hy).1) (fun y hy=>(hRight y hy).2)
    hχ hP hPS hPR hZ hZD hM hX hY
  refine ⟨C,hCpos,?_⟩
  intro H hH hs hId y
  by_cases hy:y∈K'
  · exact hB H hId y hy
  · have hzs:tsupport H⊆K':=closure_minimal hs hK'.isClosed
    have hzJ:iteratedFDeriv ℝ n H y=0:=by
      by_contra hne
      exact hy (hzs (support_iteratedFDeriv_subset (𝕜:=ℝ) n hne))
    rw [hzJ,norm_zero]
    exact hCpos.le

#print axioms tubeCriticalPhysicalPoint_exactP
#print axioms tubeCriticalPhysicalPoint_exactEnergy
#print axioms tubeCriticalPhysicalDetune_exact
#print axioms tube_actual_high_critical_morse_jets
#print axioms tube_actual_intermediate_critical_morse_jets
end Wigner.Opposing.Tube
