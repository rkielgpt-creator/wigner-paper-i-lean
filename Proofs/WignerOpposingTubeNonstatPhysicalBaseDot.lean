module
public import WignerOpposingTubeNonstatActualPhaseDot
public import WignerOpposingTubeFixedDressedDot
@[expose] public section

/-! The actual physical unpartitioned normalized angular amplitude
on the author's free coordinates (w,z,t,θ), globally smoothly
extended by zero away from positive physical time/energy. The
support is controlled by the original D,E and actual χ(t−T0).
This is the input to the periodic nonstationary recursion. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set Filter
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)
open scoped ContDiff Topology Classical

def tubeNonstatFreeIso : (TubeNonstatFreeCoord×ℝ)→ₗᵢ[ℝ](Fin 4→ℝ) where
  toLinearMap:=
    {toFun:=fun y=>tubeFreeEnergyAngle y.1.2.1 y.1.2.2 y.1.1 y.2
     map_add':=by intro x y;funext i;fin_cases i <;> rfl
     map_smul':=by intro c x;funext i;fin_cases i <;> rfl}
  norm_map':=by
    intro y
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr
      intro i
      fin_cases i
      · change ‖y.1.2.1‖≤max (max ‖y.1.1‖ (max ‖y.1.2.1‖ ‖y.1.2.2‖)) ‖y.2‖
        exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
      · change ‖y.1.2.2‖≤max (max ‖y.1.1‖ (max ‖y.1.2.1‖ ‖y.1.2.2‖)) ‖y.2‖
        exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
      · change ‖y.1.1‖≤max (max ‖y.1.1‖ (max ‖y.1.2.1‖ ‖y.1.2.2‖)) ‖y.2‖
        exact (le_max_left _ _).trans (le_max_left _ _)
      · change ‖y.2‖≤max (max ‖y.1.1‖ (max ‖y.1.2.1‖ ‖y.1.2.2‖)) ‖y.2‖
        exact le_max_right _ _
    · simp only [Prod.norm_def,max_le_iff]
      refine ⟨⟨?_,?_,?_⟩,?_⟩
      · exact norm_le_pi_norm (tubeFreeEnergyAngle y.1.2.1 y.1.2.2 y.1.1 y.2) 2
      · exact norm_le_pi_norm (tubeFreeEnergyAngle y.1.2.1 y.1.2.2 y.1.1 y.2) 0
      · exact norm_le_pi_norm (tubeFreeEnergyAngle y.1.2.1 y.1.2.2 y.1.1 y.2) 1
      · exact norm_le_pi_norm (tubeFreeEnergyAngle y.1.2.1 y.1.2.2 y.1.1 y.2) 3

def tubeNonstatPositive : Set (TubeNonstatFreeCoord×ℝ):=
  {y|0<y.1.2.1 ∧0<y.1.2.2 ∧0<y.1.1}
theorem tubeNonstatPositive_open : IsOpen tubeNonstatPositive:=by
  change IsOpen ({y:TubeNonstatFreeCoord×ℝ|0<y.1.2.1} ∩
    ({y|0<y.1.2.2} ∩ {y|0<y.1.1}))
  exact (isOpen_lt continuous_const (by fun_prop)).inter
    ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt continuous_const (by fun_prop)))

def tubeNonstatRaw (high:Bool) (e L Q:ℝ) (j:ℕ)
    (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ)
    (σ q η g:ℝ) (y:TubeNonstatFreeCoord×ℝ):ℂ :=
  tubeFixedDressedAmplitude high e L Q j χ ζ FreqMid D E (fun _=>1)
    σ q η g (tubeNonstatFreeIso y)

def tubeNonstatBase (high:Bool) (e L Q:ℝ) (j:ℕ)
    (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ)
    (σ q η g:ℝ) (y:TubeNonstatFreeCoord×ℝ):ℂ :=
  if y∈tubeNonstatPositive then tubeNonstatRaw high e L Q j χ ζ FreqMid D E σ q η g y else 0

def tubeNonstatDESupport (g:ℝ) (D E:ℝ×ℝ→ℝ):Set (TubeNonstatFreeCoord×ℝ):=
    (fun y=>(y.1.2.1,g)) ⁻¹' tsupport D ∩
    (fun y=>(y.1.2.2,y.1.1)) ⁻¹' tsupport E

theorem tubeNonstatDESupport_closed (g:ℝ) (D E:ℝ×ℝ→ℝ):
    IsClosed (tubeNonstatDESupport g D E):=
  ((isClosed_tsupport D).preimage (by fun_prop)).inter ((isClosed_tsupport E).preimage (by fun_prop))

theorem tubeNonstatRaw_zero_D (high:Bool) (e L Q:ℝ) (j:ℕ)
    (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) (σ q η g:ℝ)
    (y:TubeNonstatFreeCoord×ℝ) (h:D (y.1.2.1,g)=0):
    tubeNonstatRaw high e L Q j χ ζ FreqMid D E σ q η g y=0:=by
  have hp:Fin.append (tubeFixedScale σ q η g) (tubeNonstatFreeIso y)=
      tubePhysicalChartPoint σ q η g y.1.2.1 y.1.2.2 y.1.1 y.2:=rfl
  unfold tubeNonstatRaw tubeFixedDressedAmplitude highDressedAmplitude highDressedScalar
  rw [hp,tubePhysicalChartPoint_eq]
  simp [tubeActualHighMask,h]

theorem tubeNonstatRaw_zero_E (high:Bool) (e L Q:ℝ) (j:ℕ)
    (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) (σ q η g:ℝ)
    (y:TubeNonstatFreeCoord×ℝ) (h:E (y.1.2.2,y.1.1)=0):
    tubeNonstatRaw high e L Q j χ ζ FreqMid D E σ q η g y=0:=by
  have hp:Fin.append (tubeFixedScale σ q η g) (tubeNonstatFreeIso y)=
      tubePhysicalChartPoint σ q η g y.1.2.1 y.1.2.2 y.1.1 y.2:=rfl
  unfold tubeNonstatRaw tubeFixedDressedAmplitude highDressedAmplitude highDressedScalar
  rw [hp,tubePhysicalChartPoint_eq]
  simp [tubeActualHighMask,h]

theorem tubeNonstatBase_tsupport (high:Bool) (e L Q:ℝ) (j:ℕ)
    (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) (σ q η g:ℝ):
    tsupport (tubeNonstatBase high e L Q j χ ζ FreqMid D E σ q η g)⊆
      tubeNonstatDESupport g D E:=by
  apply closure_minimal _ (tubeNonstatDESupport_closed g D E)
  intro y hy
  have hyP:y∈tubeNonstatPositive:=by
    by_contra h
    exact hy (by simp [tubeNonstatBase,h])
  have hraw:tubeNonstatRaw high e L Q j χ ζ FreqMid D E σ q η g y≠0:=by
    simpa [Function.mem_support,tubeNonstatBase,hyP] using hy
  have hD:D (y.1.2.1,g)≠0:=fun hd=>hraw (tubeNonstatRaw_zero_D high e L Q j χ ζ FreqMid D E σ q η g y hd)
  have hE:E (y.1.2.2,y.1.1)≠0:=fun he=>hraw (tubeNonstatRaw_zero_E high e L Q j χ ζ FreqMid D E σ q η g y he)
  exact ⟨subset_tsupport _ hD,subset_tsupport _ hE⟩

theorem tubeNonstatDESupport_positive {g:ℝ} {D E:ℝ×ℝ→ℝ}
    {z₀ z₁ a b c d:ℝ} (hz:0<z₀) (ha:0<a) (hc:0<c)
    (hD:tsupport D⊆Icc z₀ z₁×ˢ univ)
    (hE:tsupport E⊆Icc c d×ˢ Icc a b):
    tubeNonstatDESupport g D E⊆tubeNonstatPositive:=by
  intro y hy
  exact ⟨hz.trans_le (hD hy.1).1.1,hc.trans_le (hE hy.2).1.1,ha.trans_le (hE hy.2).2.1⟩

theorem tubeNonstatPhysicalChart_safe {e σ q η g:ℝ}
    (hσ:0<σ) (hq:0<q) (_hη:0<η) (hg:g≠0)
    (hsmall:2*shearB e*|η*g|≤1) (hsmall2:shearB e*(η*g)^2<1)
    {y:TubeNonstatFreeCoord×ℝ} (hy:y∈tubeNonstatPositive):
    tubePhysicalChartPoint σ q η g y.1.2.1 y.1.2.2 y.1.1 y.2∈tubeHighChartOpen e:=by
  obtain ⟨h0,h1⟩:=tube_high_scalar_domain_extended (e:=e)
    (a:=σ/q) (r:=σ*q) (h:=1/q) (g:=η*g) (z:=y.1.2.1)
    (by positivity) (by positivity) (by positivity) hy.1 (by linarith) hsmall
  have hMix:=tube_mixed_domain_extended (a:=σ/q) (v:=σ/η) hy.1 hg
  rw [tubePhysicalChartPoint_eq]
  exact ⟨h0,h1,hMix,hy.2.1,hy.2.2⟩

theorem tubeNonstatRaw_smoothAt (high:Bool) (e Q:ℝ) (j:ℕ)
    {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ) {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E)
    {σ q η g:ℝ} (hσ:0<σ) (hq:0<q) (hη:0<η) (hg:g≠0)
    (hsmall:2*shearB e*|η*g|≤1) (hsmall2:shearB e*(η*g)^2<1)
    {y:TubeNonstatFreeCoord×ℝ} (hy:y∈tubeNonstatPositive):
    ContDiffAt ℝ ∞ (tubeNonstatRaw high e L Q j χ ζ FreqMid D E σ q η g) y:=by
  let M:=tubeActualHighMask high e L Q ζ FreqMid D E (fun _=>1)
  let f:=highDressedAmplitude e j q χ tubeHighChartP tubeHighChartZ M tubeHighChartX tubeHighChartY
  let x:=tubePhysicalChartPoint σ q η g y.1.2.1 y.1.2.2 y.1.1 y.2
  have hx:=tubeNonstatPhysicalChart_safe hσ hq hη hg hsmall hsmall2 hy
  have hOpen:=tubeHighChartOpen_isOpen e
  have hM:=tubeActualHighMask_smooth high e Q hL hζ hMid hD hE
    (show ContDiff ℝ ∞ (fun _ :ℝ=>(1:ℝ)) from contDiff_const)
  have hb:0<shearB e:=by unfold shearB;positivity
  have hs:=highDressedScalar_smooth e j hχ tubeHighChartP_smooth.contDiffOn
    (fun _ (hx : _ ∈ tubeHighChartOpen e)=>hx.1) (fun _ (hx : _ ∈ tubeHighChartOpen e)=>hx.2.1) tubeHighChartZ_smooth.contDiffOn (fun _ (hx : _ ∈ tubeHighChartOpen e)=>hx.2.2.1) hM
  have hGf:=high_joint_exp_smooth hb q tubeHighChartP_smooth.contDiffOn
    (fun _ (hx : _ ∈ tubeHighChartOpen e)=>hx.2.1) (tubeHighChartX_smooth e) (tubeHighChartY_smooth e)
  have hF:ContDiffAt ℝ ∞ f x:=((hs.mul hGf) x hx).contDiffAt (hOpen.mem_nhds hx)
  have hp:ContDiff ℝ ∞ (fun y:TubeNonstatFreeCoord×ℝ=>
      tubePhysicalChartPoint σ q η g y.1.2.1 y.1.2.2 y.1.1 y.2):=by
    apply contDiff_pi.2
    intro i
    simp_rw [tubePhysicalChartPoint_eq]
    fin_cases i <;> simp <;> fun_prop
  change ContDiffAt ℝ ∞ (f ∘ fun y : TubeNonstatFreeCoord × ℝ => tubePhysicalChartPoint σ q η g y.1.2.1 y.1.2.2 y.1.1 y.2) y
  exact hF.comp y hp.contDiffAt

theorem tubeNonstatBase_smooth (high:Bool) (e Q:ℝ) (j:ℕ)
    {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ) {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E)
    {z₀ z₁ a b c d:ℝ} (hz:0<z₀) (ha:0<a) (hc:0<c)
    (hDS:tsupport D⊆Icc z₀ z₁×ˢ univ) (hES:tsupport E⊆Icc c d×ˢ Icc a b)
    {σ q η g:ℝ} (hσ:0<σ) (hq:0<q) (hη:0<η) (hg:g≠0)
    (hsmall:2*shearB e*|η*g|≤1) (hsmall2:shearB e*(η*g)^2<1):
    ContDiff ℝ ∞ (tubeNonstatBase high e L Q j χ ζ FreqMid D E σ q η g):=by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy:y∈tubeNonstatPositive
  · have hr:=tubeNonstatRaw_smoothAt high e Q j hL hχ hζ hMid hD hE hσ hq hη hg hsmall hsmall2 hy
    have he:tubeNonstatBase high e L Q j χ ζ FreqMid D E σ q η g=ᶠ[𝓝 y]
        tubeNonstatRaw high e L Q j χ ζ FreqMid D E σ q η g:=by
      filter_upwards [tubeNonstatPositive_open.mem_nhds hy] with x hx
      simp [tubeNonstatBase,hx]
    exact hr.congr_of_eventuallyEq he
  · have hn:y∉tsupport (tubeNonstatBase high e L Q j χ ζ FreqMid D E σ q η g):=by
      intro hh
      exact hy (tubeNonstatDESupport_positive hz ha hc hDS hES
        (tubeNonstatBase_tsupport high e L Q j χ ζ FreqMid D E σ q η g hh))
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)

#print axioms tubeNonstatPositive_open
#print axioms tubeNonstatRaw_zero_D
#print axioms tubeNonstatRaw_zero_E
#print axioms tubeNonstatBase_tsupport
#print axioms tubeNonstatDESupport_positive
#print axioms tubeNonstatPhysicalChart_safe
#print axioms tubeNonstatRaw_smoothAt
#print axioms tubeNonstatBase_smooth
end Wigner.Opposing.Tube
