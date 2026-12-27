module
public import WignerOpposingTubeAngularJointInverseDot
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-! The literal compact joint Morse extension. The chart image need
not be a common rectangular interval. Compact support is transported
by the actual parameter-preserving inverse, then extended by zero
across its open image. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set Filter
open scoped ContDiff Topology

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def tubeZeroExtend (U:Set E) (f:E→ℂ) (x:E):ℂ := by
  classical
  exact if x∈U then f x else 0

theorem tube_zero_extend_smooth {U K:Set E} (hU:IsOpen U) (hK:IsCompact K)
    (hKU:K⊆U) {f:E→ℂ} (hf:ContDiffOn ℝ ∞ f U)
    (hzero:∀x∈U,x∉K→f x=0):
    ContDiff ℝ ∞ (tubeZeroExtend U f) ∧ Function.support (tubeZeroExtend U f)⊆K := by
  classical
  have hs:Function.support (tubeZeroExtend U f)⊆K:=by
    intro x hx
    by_contra h
    apply hx
    unfold tubeZeroExtend
    by_cases hu:x∈U
    · simp [hu,hzero x hu h]
    · simp [hu]
  refine ⟨?_,hs⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx:x∈U
  · refine ((hf x hx).contDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hx] with y hy
    simp [tubeZeroExtend,hy]
  · have hnot:x∉K:=fun h=>hx (hKU h)
    have he:tubeZeroExtend U f=ᶠ[𝓝 x] (fun _=>0):=by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hnot] with y hy
      by_contra h
      exact hy (hs h)
    exact contDiffAt_const.congr_of_eventuallyEq he

def tubeChartJacobian (v:E×ℝ→ℝ) (x:E×ℝ):ℝ:=
  (fderiv ℝ v x) (0,1)

theorem tubeChartJacobian_smooth {v:E×ℝ→ℝ} {U:Set (E×ℝ)}
    (hU:IsOpen U) (hv:ContDiffOn ℝ ∞ v U):
    ContDiffOn ℝ ∞ (tubeChartJacobian v) U := by
  have hd:ContDiffOn ℝ ∞ (fderiv ℝ v) U :=
    hv.fderiv_of_isOpen hU (by simp)
  exact ((ContinuousLinearMap.apply ℝ ℝ ((0,1):E×ℝ)).contDiff.comp_contDiffOn hd)

variable [CompleteSpace E]

/-- Exact globally smooth joint pullback, with the actual reciprocal
Jacobian and NO assumed common image interval. Support is the compact
image of the original support. The physical amplitude may depend on
all normalized parameters; only support and actual smoothness are used. -/
theorem tube_joint_morse_compact_extension (v:E×ℝ→ℝ)
    {D:Set E} {I:Set ℝ} (hD:IsOpen D) (hI:IsOpen I)
    (hv:ContDiffOn ℝ ∞ v (D×ˢ I))
    (hJ:∀ x∈D×ˢ I,0<tubeChartJacobian v x)
    (hmono:∀p∈D,StrictMonoOn (fun θ=>v (p,θ)) I)
    {K:Set (E×ℝ)} (hK:IsCompact K) (hKU:K⊆D×ˢ I)
    (f:E×ℝ→ℂ) (hf:ContDiffOn ℝ ∞ f (D×ˢ I))
    (hf0:∀x∈D×ˢ I,x∉K→f x=0):
    let R:=tubeTriangular v '' (D×ˢ I)
    let K':=tubeTriangular v '' K
    ∃ (H:E×ℝ→ℂ) (M:ℝ),ContDiff ℝ ∞ H ∧ IsCompact K' ∧ K'⊆R ∧
      Function.support H⊆K' ∧ 0<M ∧
      (∀ p w,w∉Icc (-M) M→H (p,w)=0) ∧
      (∀ x∈D×ˢ I,H (tubeTriangular v x)*(tubeChartJacobian v x:ℂ)=f x) := by
  classical
  intro R K'
  let U:=D×ˢ I
  have hU:IsOpen U:=hD.prod hI
  have hvat(x:E×ℝ)(hx:x∈U):ContDiffAt ℝ ∞ v x:=
    (hv x hx).contDiffAt (hU.mem_nhds hx)
  have hder(x:E×ℝ)(hx:x∈U):deriv (fun θ=>v (x.1,θ)) x.2≠0:=by
    rw [←tubeTriangular_derivative_second ((hvat x hx).differentiableAt (by simp))]
    exact (hJ x hx).ne'
  obtain ⟨G,hR,hLeft,hRight,hParameter,hG⟩:=tubeTriangular_globalInverse v hD hI hvat hder hmono
  have hMap:MapsTo G R U:=fun x hx=>(hRight x hx).1
  have hT0:ContDiffOn ℝ ∞ (tubeTriangular v) U:=contDiffOn_fst.prodMk hv
  have hK':IsCompact K':=hK.image_of_continuousOn (hT0.continuousOn.mono hKU)
  have hK'R:K'⊆R:=Set.image_mono hKU
  let A:E×ℝ→ℂ:=fun y=>f (G y)/(tubeChartJacobian v (G y):ℂ)
  have hJac:ContDiffOn ℝ ∞ (fun y=>(tubeChartJacobian v (G y):ℂ)) R:=
    Complex.ofRealCLM.contDiff.comp_contDiffOn ((tubeChartJacobian_smooth hU hv).comp hG hMap)
  have hA:ContDiffOn ℝ ∞ A R:=
    by
      have hi:ContDiffOn ℝ ∞ (fun y=>(tubeChartJacobian v (G y))⁻¹) R:=
        ((tubeChartJacobian_smooth hU hv).comp hG hMap).fun_inv
          (fun y hy=>(hJ (G y) (hMap hy)).ne')
      have hh:ContDiffOn ℝ ∞ (fun y=>(tubeChartJacobian v (G y))⁻¹ • f (G y)) R:=
        hi.fun_smul (hf.comp hG hMap)
      simpa only [A,div_eq_mul_inv,Complex.real_smul,Complex.ofReal_inv,mul_comm] using hh
  have hA0(y:E×ℝ)(hy:y∈R)(hy':y∉K'):A y=0:=by
    have hGK:G y∉K:=fun hk=>hy' ⟨G y,hk,(hRight y hy).2⟩
    unfold A
    rw [hf0 _ (hMap hy) hGK,zero_div]
  obtain ⟨hH,hSupport⟩:=tube_zero_extend_smooth hR hK' hK'R hA hA0
  let H:=tubeZeroExtend R A
  obtain ⟨B,hB⟩:=hK'.exists_bound_of_continuousOn
    (continuous_snd.continuousOn:ContinuousOn (fun p:E×ℝ=>p.2) K')
  let M:=1+|B|
  have hM:0<M:=by dsimp [M];positivity
  refine ⟨H,M,hH,hK',hK'R,hSupport,hM,?_,?_⟩
  · intro p w hw
    by_contra h
    have hm:(p,w)∈K':=hSupport h
    have hb:|w|≤B:=by simpa [Real.norm_eq_abs] using hB (p,w) hm
    have hh:|w|≤M:=hb.trans (by dsimp [M];linarith [le_abs_self B])
    exact hw (abs_le.mp hh)
  · intro x hx
    have hTx:tubeTriangular v x∈R:=⟨x,hx,rfl⟩
    change tubeZeroExtend R A (tubeTriangular v x)*(tubeChartJacobian v x:ℂ)=f x
    simp only [tubeZeroExtend,hTx,if_true,A,hLeft x hx]
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hJ x hx).ne')

#print axioms tube_zero_extend_smooth
#print axioms tubeChartJacobian_smooth
#print axioms tube_joint_morse_compact_extension
end Wigner.Opposing.Tube
