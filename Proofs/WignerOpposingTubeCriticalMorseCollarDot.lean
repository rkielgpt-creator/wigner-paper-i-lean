module
public import WignerOpposingTubeActualCriticalMorseJetsDot
public import WignerOpposingTubeMorseGaussianFresnelDot
public import WignerOpposingTubeZeroSeamMorseDot
@[expose] public section

/-! Actual closed angular collars inside the open critical inverse
chart. The radius 3/16 retains all source support (radius 1/8) and
leaves strict open chart margin (radius 1/4). This is a physical
Morse variable, not a fixed fictitious image interval. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set
open scoped ContDiff Topology

def tubeCriticalPacketParam (s:Fin 6→ℝ) (ν:ℝ) (x:TubePacketCoord):TubeCriticalParam :=
  (s,(ν,(x.2.1,(x.2.2,x.1))))

theorem tubeCriticalSliceAttach_param (s:Fin 6→ℝ) (ν:ℝ) (x:TubePacketCoord) (v:ℝ):
    tubeCriticalSliceAttach s ν (x,v)=(tubeCriticalPacketParam s ν x,v):=rfl

def tubeCriticalAngleCoord (positive flip:Bool) (p:TubeCriticalParam) (θ:ℝ):ℝ :=
  tubeCriticalMorseCoord positive flip (p,θ-tubeCriticalBranch flip p)

def tubeCriticalAngleJac (positive flip:Bool) (p:TubeCriticalParam) (θ:ℝ):ℝ :=
  tubeChartJacobian (tubeCriticalMorseCoord positive flip) (p,θ-tubeCriticalBranch flip p)

theorem tubeCritical_collar_inside {e:ℝ} {positive flip:Bool} {p:TubeCriticalParam}
    (hp:p∈tubeCriticalDomain e positive) {θ:ℝ}
    (hθ:θ∈Icc (tubeCriticalBranch flip p-3/16) (tubeCriticalBranch flip p+3/16)):
    (p,θ-tubeCriticalBranch flip p)∈tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4):=
  ⟨hp,⟨by linarith [hθ.1],by linarith [hθ.2]⟩⟩

theorem tubeCritical_collar_angle_ranges {e:ℝ} {positive flip:Bool} {p:TubeCriticalParam}
    (hp:p∈tubeCriticalDomain e positive):
    (if flip then 0≤tubeCriticalBranch flip p-3/16 ∧
        tubeCriticalBranch flip p+3/16≤2*Real.pi
      else -(Real.pi/2)≤tubeCriticalBranch flip p-3/16 ∧
        tubeCriticalBranch flip p+3/16≤Real.pi/2):=by
  obtain ⟨h0,hπ⟩:=tube_angular_centers_shifted_dot hp.2.2.le
  have hpi:=Real.two_le_pi
  cases flip
  · change -(Real.pi/2)≤tubeAngularCritical0 (tubeCriticalAmpParam p) p.2.1-3/16 ∧
      tubeAngularCritical0 (tubeCriticalAmpParam p) p.2.1+3/16≤Real.pi/2
    exact ⟨by linarith [h0.1],by linarith [h0.2]⟩
  · change 0≤tubeAngularCriticalPi (tubeCriticalAmpParam p) p.2.1-3/16 ∧
      tubeAngularCriticalPi (tubeCriticalAmpParam p) p.2.1+3/16≤2*Real.pi
    exact ⟨by linarith [hπ.1],by linarith [hπ.2]⟩

theorem tubeCriticalAngleCoord_hasDerivAt {e:ℝ} {positive flip:Bool} {p:TubeCriticalParam}
    (hp:p∈tubeCriticalDomain e positive) {θ:ℝ}
    (hθ:θ∈Icc (tubeCriticalBranch flip p-3/16) (tubeCriticalBranch flip p+3/16)):
    HasDerivAt (tubeCriticalAngleCoord positive flip p) (tubeCriticalAngleJac positive flip p θ) θ:=by
  let U:=tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4)
  let v:=tubeCriticalMorseCoord positive flip
  let x:TubeCriticalParam×ℝ:=(p,θ-tubeCriticalBranch flip p)
  have hx:x∈U:=tubeCritical_collar_inside hp hθ
  have hU:IsOpen U:=(tubeCriticalDomain_open e positive).prod isOpen_Ioo
  have hv:ContDiffAt ℝ ∞ v x:=((tubeCriticalMorseCoord_smooth flip) x hx).contDiffAt (hU.mem_nhds hx)
  have hDer:HasDerivAt (fun u:ℝ=>v (p,u))
      (fderiv ℝ v x (0,1)) x.2:=
    ((hv.differentiableAt (by simp)).hasFDerivAt.comp x.2
      (hasFDerivAt_prodMk_right p x.2)).hasDerivAt
  have hshift:HasDerivAt (fun u:ℝ=>u-tubeCriticalBranch flip p) 1 θ:=
    (hasDerivAt_id θ).sub_const _
  have hcomp := hDer.comp θ hshift
  rw [mul_one] at hcomp
  exact hcomp

theorem tubeCriticalAngleJac_continuousOn {e:ℝ} {positive flip:Bool} {p:TubeCriticalParam}
    (hp:p∈tubeCriticalDomain e positive):
    ContinuousOn (tubeCriticalAngleJac positive flip p)
      (Icc (tubeCriticalBranch flip p-3/16) (tubeCriticalBranch flip p+3/16)):=by
  let U:=tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4)
  have hU:IsOpen U:=(tubeCriticalDomain_open e positive).prod isOpen_Ioo
  exact (tubeChartJacobian_smooth hU (tubeCriticalMorseCoord_smooth flip)).continuousOn.comp
    (by fun_prop) (fun θ hθ=>tubeCritical_collar_inside hp hθ)

theorem tubeCriticalAngleCoord_strictMono {e:ℝ} {positive flip:Bool} {p:TubeCriticalParam}
    (hp:p∈tubeCriticalDomain e positive):
    StrictMonoOn (tubeCriticalAngleCoord positive flip p)
      (Icc (tubeCriticalBranch flip p-3/16) (tubeCriticalBranch flip p+3/16)):=by
  intro θ hθ ψ hψ hlt
  exact tubeCriticalMorseCoord_strictMono flip hp
    (tubeCritical_collar_inside hp hθ).2 (tubeCritical_collar_inside hp hψ).2
    (sub_lt_sub_right hlt _)

theorem tubeCriticalAngleJac_uniform (e:ℝ) (positive flip:Bool)
    {K:Set TubeCriticalParam} (hK:IsCompact K) (hKD:K⊆tubeCriticalDomain e positive):
    ∃ Jmax:ℝ,0<Jmax ∧∀ p∈K,∀θ∈Icc (tubeCriticalBranch flip p-3/16) (tubeCriticalBranch flip p+3/16),
      0<tubeCriticalAngleJac positive flip p θ ∧tubeCriticalAngleJac positive flip p θ≤Jmax:=by
  let U:=tubeCriticalDomain e positive×ˢ Ioo (-(1/4:ℝ)) (1/4)
  let S:=K×ˢ Icc (-(3/16:ℝ)) (3/16)
  let v:=tubeCriticalMorseCoord positive flip
  have hU:IsOpen U:=(tubeCriticalDomain_open e positive).prod isOpen_Ioo
  have hS:IsCompact S:=hK.prod isCompact_Icc
  have hSU:S⊆U:=prod_mono hKD (fun _ hx=>⟨by linarith [hx.1],by linarith [hx.2]⟩)
  obtain ⟨B,hB⟩:=hS.exists_bound_of_continuousOn
    (((tubeChartJacobian_smooth hU (tubeCriticalMorseCoord_smooth flip)).continuousOn).mono hSU)
  refine ⟨max 1 B,by positivity,?_⟩
  intro p hp θ hθ
  have hx:(p,θ-tubeCriticalBranch flip p)∈S:=⟨hp,⟨by linarith [hθ.1],by linarith [hθ.2]⟩⟩
  have hJpos:0<tubeCriticalAngleJac positive flip p θ:=
    (div_pos (Real.sqrt_pos.2 (abs_pos.mpr (tubeCriticalAmpParam_ne (hKD hp))))
      (by norm_num : (0:ℝ)<2)).trans_le
      (tubeCriticalMorseCoord_jacobian_positive flip (hSU hx))
  refine ⟨hJpos,?_⟩
  have hh:=hB _ hx
  exact (le_abs_self _).trans ((by simpa [Real.norm_eq_abs,tubeCriticalAngleJac,v] using hh : 
    |tubeCriticalAngleJac positive flip p θ|≤B).trans (le_max_right 1 B))

/-- The fixed-slice compact support projects precisely to the true
parameter compact set. Every supported Morse variable lies in the
actual angle collar's image, including endpoints. -/
theorem tubeCriticalSliceSection {e:ℝ} {positive flip:Bool} (s:Fin 6→ℝ) (ν:ℝ)
    {K:Set TubeCriticalParam} (hKD:K⊆tubeCriticalDomain e positive)
    (x:TubePacketCoord) (v:ℝ)
    (hv:tubeCriticalSliceAttach s ν (x,v)∈
      tubeTriangular (tubeCriticalMorseCoord positive flip) '' (K×ˢ Icc (-(1/8:ℝ)) (1/8))):
    let p:=tubeCriticalPacketParam s ν x
    p∈K ∧ v∈Icc
      (tubeCriticalAngleCoord positive flip p (tubeCriticalBranch flip p-3/16))
      (tubeCriticalAngleCoord positive flip p (tubeCriticalBranch flip p+3/16)):=by
  intro p
  obtain ⟨y,hy,heq⟩:=hv
  have hpy:y.1=p:=congrArg Prod.fst heq
  have hvy:tubeCriticalMorseCoord positive flip (p,y.2)=v:=by
    have h:=congrArg Prod.snd heq
    change tubeCriticalMorseCoord positive flip (y.1,y.2)=v at h
    simpa only [hpy] using h
  have hp:p∈K:=hpy▸hy.1
  have hMono:=tubeCriticalMorseCoord_strictMono flip (hKD hp)
  have hL:-(3/16:ℝ)∈Ioo (-(1/4:ℝ)) (1/4):=by norm_num
  have hR:(3/16:ℝ)∈Ioo (-(1/4:ℝ)) (1/4):=by norm_num
  have hY:y.2∈Ioo (-(1/4:ℝ)) (1/4):=⟨by linarith [hy.2.1],by linarith [hy.2.2]⟩
  refine ⟨hp,?_⟩
  rw [←hvy]
  unfold tubeCriticalAngleCoord
  have hl:tubeCriticalBranch flip p-3/16-tubeCriticalBranch flip p=-(3/16:ℝ):=by ring
  have hr:tubeCriticalBranch flip p+3/16-tubeCriticalBranch flip p=(3/16:ℝ):=by ring
  rw [hl,hr]
  exact ⟨(hMono hL hY (by linarith [hy.2.1])).le,(hMono hY hR (by linarith [hy.2.2])).le⟩

#print axioms tubeCriticalSliceAttach_param
#print axioms tubeCritical_collar_inside
#print axioms tubeCritical_collar_angle_ranges
#print axioms tubeCriticalAngleCoord_hasDerivAt
#print axioms tubeCriticalAngleJac_continuousOn
#print axioms tubeCriticalAngleCoord_strictMono
#print axioms tubeCriticalAngleJac_uniform
#print axioms tubeCriticalSliceSection
end Wigner.Opposing.Tube
