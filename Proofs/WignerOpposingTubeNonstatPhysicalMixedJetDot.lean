module
public import WignerOpposingTubeNonstatPhysicalDetuneDot
@[expose] public section

/-! Physical scale compactification and actual base ordinary mixed
angular jets on a retained high/intermediate band. The true
cutoff support supplies the positive energy/time bounds and
detuning constraint. No bound on a nonphysical totalized chart
value is used. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set Filter
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)
open scoped ContDiff Topology

def tubeNonstatChartBound (ηmax G z₁ b d:ℝ):ℝ:=
  1+|ηmax|+|G|+|z₁|+|b|+|d|+2*Real.pi

theorem tubeNonstatChartCompact {R q η g ηmax gmin G z₀ z₁ a b c d:ℝ}
    (hR:1≤R) (hq:1≤q) (hqR:q^2≤R) (hη:0<η) (hηmax:η≤ηmax)
    (hRη:1≤R*η) (hgmin:gmin≤|g|) (hgmax:|g|≤G)
    (hz₀:0<z₀) (ha:0<a) (hc:0<c)
    {D E:ℝ×ℝ→ℝ} (hDS:tsupport D⊆Icc z₀ z₁×ˢ univ)
    (hES:tsupport E⊆Icc c d×ˢ Icc a b)
    {y:TubeNonstatFreeCoord×ℝ} (hy:y ∈ tubeNonstatDESupport g D E)
    (hθ:y.2∈Icc (0:ℝ) (2*Real.pi)):
    tubePhysicalChartPoint (1/R) q η g y.1.2.1 y.1.2.2 y.1.1 y.2∈
      tubeHighChartCompact (tubeNonstatChartBound ηmax G z₁ b d) ηmax gmin G z₀ (min a c):=by
  have hz:= (hDS hy.1).1
  have hU:= (hES hy.2).1
  have hV:= (hES hy.2).2
  have hσ:0<1/R:=by positivity
  have hq0:0<q:=zero_lt_one.trans_le hq
  have hR0:0<R:=zero_lt_one.trans_le hR
  have hqle:q≤R:=(by nlinarith : q≤q^2).trans hqR
  have hRinv:1/R≤1:=(div_le_one hR0).2 hR
  have hs0:(1/R)/q≤1:=(div_le_one hq0).2 (hRinv.trans hq)
  have hs1:(1/R)*q≤1:=by rw [one_div,mul_comm,←div_eq_mul_inv];exact (div_le_one hR0).2 hqle
  have hs2:1/q≤1:=(div_le_one hq0).2 hq
  have hs3:(1/R)/η≤1:=by
    rw [div_div]
    exact (div_le_one (by positivity : 0<R*η)).2 hRη
  let B:=tubeNonstatChartBound ηmax G z₁ b d
  have hB :1≤B:=by dsimp [B,tubeNonstatChartBound];linarith [abs_nonneg ηmax,abs_nonneg G,abs_nonneg z₁,abs_nonneg b,abs_nonneg d,Real.pi_pos]
  have hηB:η≤B:=by dsimp [B,tubeNonstatChartBound];linarith [le_abs_self ηmax,abs_nonneg G,abs_nonneg z₁,abs_nonneg b,abs_nonneg d,Real.pi_pos]
  have hgB:|g|≤B:=by dsimp [B,tubeNonstatChartBound];linarith [le_abs_self G,abs_nonneg ηmax,abs_nonneg z₁,abs_nonneg b,abs_nonneg d,Real.pi_pos]
  have hzB:y.1.2.1≤B:=by dsimp [B,tubeNonstatChartBound];linarith [hz.2,le_abs_self z₁,abs_nonneg ηmax,abs_nonneg G,abs_nonneg b,abs_nonneg d,Real.pi_pos]
  have hUB:y.1.2.2≤B:=by dsimp [B,tubeNonstatChartBound];linarith [hU.2,le_abs_self d,abs_nonneg ηmax,abs_nonneg G,abs_nonneg z₁,abs_nonneg b,Real.pi_pos]
  have hVB:y.1.1≤B:=by dsimp [B,tubeNonstatChartBound];linarith [hV.2,le_abs_self b,abs_nonneg ηmax,abs_nonneg G,abs_nonneg z₁,abs_nonneg d,Real.pi_pos]
  have hθB:y.2≤B:=by dsimp [B,tubeNonstatChartBound];linarith [hθ.2,abs_nonneg ηmax,abs_nonneg G,abs_nonneg z₁,abs_nonneg b,abs_nonneg d]
  rw [tubePhysicalChartPoint_eq]
  refine ⟨?_,by simp; positivity,by simp; positivity,by simp; positivity,hη.le,hηmax,hgmin,hgmax,hz.1,
    (min_le_right _ _).trans hU.1,(min_le_left _ _).trans hV.1⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hB)).mpr
  intro i
  fin_cases i
  · simpa [Real.norm_eq_abs,abs_of_pos hR0,abs_of_pos hq0,abs_of_pos hη] using hs0.trans hB
  · simpa [Real.norm_eq_abs,abs_of_pos hR0,abs_of_pos hq0,abs_of_pos hη] using hs1.trans hB
  · simpa [Real.norm_eq_abs,abs_of_pos hR0,abs_of_pos hq0,abs_of_pos hη] using hs2.trans hB
  · simpa [Real.norm_eq_abs,abs_of_pos hR0,abs_of_pos hq0,abs_of_pos hη] using hs3.trans hB
  · simpa [Real.norm_eq_abs,abs_of_nonneg hη.le] using hηB
  · simpa [Real.norm_eq_abs] using hgB
  · simpa [Real.norm_eq_abs,abs_of_nonneg (hz₀.le.trans hz.1)] using hzB
  · simpa [Real.norm_eq_abs,abs_of_nonneg (hc.le.trans hU.1)] using hUB
  · simpa [Real.norm_eq_abs,abs_of_nonneg (ha.le.trans hV.1)] using hVB
  · simpa [Real.norm_eq_abs,abs_of_nonneg hθ.1] using hθB

def tubeNonstatJointIso:(TubeNonstatFreeCoord×ℝ)→ₗᵢ[ℝ]TubeHighJointCoord:=
  (affineFinAppendZeroIsoDot 6 4).comp tubeNonstatFreeIso

theorem tubeNonstatJointAttach (σ q η g:ℝ) (y:TubeNonstatFreeCoord×ℝ):
    tubePhysicalChartPoint σ q η g y.1.2.1 y.1.2.2 y.1.1 y.2=
      Fin.append (tubeFixedScale σ q η g) (0:Fin 4→ℝ)+tubeNonstatJointIso y:=
  (affineFinAppend_attach_dot (tubeFixedScale σ q η g) (tubeNonstatFreeIso y)).symm

theorem tubeNonstatBase_jet_le_joint (high:Bool) (e Q:ℝ) (j k:ℕ)
    {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ) {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E)
    {σ q η g:ℝ} {y:TubeNonstatFreeCoord×ℝ} (hy:y∈tubeNonstatPositive)
    (hx:tubePhysicalChartPoint σ q η g y.1.2.1 y.1.2.2 y.1.1 y.2∈tubeHighChartOpen e):
    let M:=tubeActualHighMask high e L Q ζ FreqMid D E (fun _=>1)
    ‖iteratedFDeriv ℝ k (tubeNonstatBase high e L Q j χ ζ FreqMid D E σ q η g) y‖≤
      ‖iteratedFDeriv ℝ k (highDressedAmplitude e j q χ tubeHighChartP tubeHighChartZ M
        tubeHighChartX tubeHighChartY)
        (tubePhysicalChartPoint σ q η g y.1.2.1 y.1.2.2 y.1.1 y.2)‖:=by
  intro M
  let f:=highDressedAmplitude e j q χ tubeHighChartP tubeHighChartZ M tubeHighChartX tubeHighChartY
  let x:=tubePhysicalChartPoint σ q η g y.1.2.1 y.1.2.2 y.1.1 y.2
  have hOpen:=tubeHighChartOpen_isOpen e
  have hM:=tubeActualHighMask_smooth high e Q hL hζ hMid hD hE
    (show ContDiff ℝ ∞ (fun _ :ℝ=>(1:ℝ)) from contDiff_const)
  have hb:0<shearB e:=by unfold shearB;positivity
  have hs:=highDressedScalar_smooth e j hχ tubeHighChartP_smooth.contDiffOn
    (fun _ (hx : _ ∈ tubeHighChartOpen e)=>hx.1) (fun _ (hx : _ ∈ tubeHighChartOpen e)=>hx.2.1) tubeHighChartZ_smooth.contDiffOn (fun _ (hx : _ ∈ tubeHighChartOpen e)=>hx.2.2.1) hM
  have hGf:=high_joint_exp_smooth hb q tubeHighChartP_smooth.contDiffOn
    (fun _ (hx : _ ∈ tubeHighChartOpen e)=>hx.2.1) (tubeHighChartX_smooth e) (tubeHighChartY_smooth e)
  have hF:ContDiffAt ℝ ∞ f x:=((hs.mul hGf) x hx).contDiffAt (hOpen.mem_nhds hx)
  have he:tubeNonstatBase high e L Q j χ ζ FreqMid D E σ q η g=ᶠ[𝓝 y]
      tubeNonstatRaw high e L Q j χ ζ FreqMid D E σ q η g:=by
    filter_upwards [tubeNonstatPositive_open.mem_nhds hy] with u hu
    simp [tubeNonstatBase,hu]
  have heJ:= (he.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds
  rw [heJ]
  let a₀:=Fin.append (tubeFixedScale σ q η g) (0:Fin 4→ℝ)
  have hx':x=a₀+tubeNonstatJointIso y:=tubeNonstatJointAttach σ q η g y
  have hF':ContDiffAt ℝ ∞ f (a₀+tubeNonstatJointIso y):=hx' ▸ hF
  have hJ:= (affineSlice_allJets_le_dot a₀ tubeNonstatJointIso hF').2 k
  have heq:tubeNonstatRaw high e L Q j χ ζ FreqMid D E σ q η g=
      fun u=>f (a₀+tubeNonstatJointIso u):=by
    funext u
    rw [←tubeNonstatJointAttach]
    rfl
  rw [←heq,←hx'] at hJ
  exact hJ

#print axioms tubeNonstatChartCompact
#print axioms tubeNonstatJointAttach
#print axioms tubeNonstatBase_jet_le_joint
end Wigner.Opposing.Tube
