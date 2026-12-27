module
public import WignerOpposingTubeMorseGaussianFresnelDot

@[expose] public section

/-! The zero-centered Morse chart crosses the angular periodic seam.
Shift only the width-estimate variable by π, preserving the actual
inverse chart and original oscillatory phase. At high p≥1 the true
Gaussian is smaller than its shifted Gaussian on this chart. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set
open scoped BigOperators ContDiff

theorem high_polarD_square (r s θ:ℝ):
    squareNorm (highD (polarX r) (polarY s θ))=
      (r-s)^2+2*r*s*(1-Real.cos θ):=by
  simp only [squareNorm,highD,polarX,polarY,Fin.sum_univ_four]
  norm_num
  nlinarith only [congrArg (fun t:ℝ=>s^2*t) (Real.cos_sq_add_sin_sq θ)]

theorem high_polar_seam_energy_difference (p r s θ:ℝ):
    highPolarEnergy p r s θ-highPolarEnergy p r s (θ+Real.pi)=
      4*r*s*(p^2-1)*Real.cos θ:=by
  unfold highPolarEnergy
  simp_rw [polar_highP_square,high_polarD_square,Real.cos_add_pi]
  ring

theorem high_polar_seam_energy_le {p r s θ:ℝ}
    (hp:1≤p) (hr:0≤r) (hs:0≤s) (hθ:θ∈Icc (-(Real.pi/2)) (Real.pi/2)):
    highPolarEnergy p r s (θ+Real.pi)≤highPolarEnergy p r s θ:=by
  have hp2:0≤p^2-1:=by nlinarith
  have hv:0≤4*r*s*(p^2-1)*Real.cos θ:=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr) hs) hp2)
      (Real.cos_nonneg_of_mem_Icc hθ)
  linarith only [high_polar_seam_energy_difference p r s θ,hv]

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- The same actual native Fresnel estimate on the zero-centered signed
chart, not a fictitious one-sided cutoff at the periodic seam. -/
theorem high_zero_seam_morse_fresnel (H:E×ℝ→ℂ) (hH:ContDiff ℝ ∞ H)
    {A B:ℝ} (hS:∀x v,v∉Icc A B→H (x,v)=0)
    (n:ℕ) (x:E) {p r s a c C D l u L:ℝ}
    (hp:1≤p) (ha:0<a) (hc:0<c) (hC:0≤C) (hD:0≤D)
    (hr:a≤r) (hs:a≤s) (hl: -(Real.pi/2)≤l) (hlu:l≤u) (hu:u≤Real.pi/2) (hL:L≠0)
    {φ J:ℝ→ℝ} (hφ:∀θ∈uIcc l u,HasDerivAt φ (J θ) θ)
    (hJ:ContinuousOn J (uIcc l u)) (hφord:φ l≤φ u)
    (hJU:∀θ∈Icc l u,J θ≤D)
    {S:Set (E×ℝ)} (hClosed:IsClosed S) (hSupp:Function.support H⊆S)
    (hSect:∀v,(x,v)∈S→v∈Icc (φ l) (φ u))
    (hjet:∀θ∈Icc l u,∀k:ℕ,k=n∨k=n+1→
      ‖iteratedFDeriv ℝ k H (x,φ θ)‖≤
        C*p^k*Real.exp (-c*highPolarEnergy p r s θ)):
    let C₀:=Real.sqrt (D*Real.sqrt (Real.pi/(2*c*(4*a^2/Real.pi^2))))*C*p^n
    ‖iteratedFDeriv ℝ n (tubeJointChirp H L) x‖≤
      Real.sqrt (2*Real.pi/|L|)*(C₀*Real.sqrt (Real.pi*(1+(2*Real.pi)⁻¹^2))) := by
  let φ':ℝ→ℝ:=fun θ=>φ (θ-Real.pi)
  let J':ℝ→ℝ:=fun θ=>J (θ-Real.pi)
  have hl':0≤l+Real.pi:=by linarith [Real.pi_pos]
  have hlu':l+Real.pi≤u+Real.pi:=by linarith
  have hu':u+Real.pi≤2*Real.pi:=by linarith [Real.pi_pos]
  have hm(θ:ℝ)(hθ:θ∈Icc (l+Real.pi) (u+Real.pi)):θ-Real.pi∈Icc l u:=by
    exact ⟨by linarith [hθ.1],by linarith [hθ.2]⟩
  have hφ'(θ:ℝ)(hθ:θ∈uIcc (l+Real.pi) (u+Real.pi)):HasDerivAt φ' (J' θ) θ:=by
    rw [Set.uIcc_of_le hlu'] at hθ
    have h:=hφ (θ-Real.pi) (by rw [Set.uIcc_of_le hlu]; exact hm θ hθ)
    have hf:HasDerivAt (fun v:ℝ=>v-Real.pi) 1 θ:=(hasDerivAt_id θ).sub_const _
    have hcomp := h.hasFDerivAt.comp_hasDerivAt θ hf
    rw [ContinuousLinearMap.toSpanSingleton_apply_one] at hcomp
    exact hcomp
  have hJ':ContinuousOn J' (uIcc (l+Real.pi) (u+Real.pi)):=by
    apply hJ.comp (by fun_prop)
    intro θ hθ
    rw [Set.uIcc_of_le hlu'] at hθ
    rw [Set.uIcc_of_le hlu]
    exact hm θ hθ
  have hlE:φ' (l+Real.pi)=φ l:=by simp [φ']
  have huE:φ' (u+Real.pi)=φ u:=by simp [φ']
  have hord:φ' (l+Real.pi)≤φ' (u+Real.pi):=by simpa only [hlE,huE] using hφord
  have hJbound:∀θ∈Icc (l+Real.pi) (u+Real.pi),J' θ≤D:=
    fun θ hθ=>hJU _ (hm θ hθ)
  have hSect':∀v,(x,v)∈S→v∈Icc (φ' (l+Real.pi)) (φ' (u+Real.pi)):=by
    simpa only [hlE,huE] using hSect
  have hjet':∀θ∈Icc (l+Real.pi) (u+Real.pi),∀k:ℕ,k=n∨k=n+1→
    ‖iteratedFDeriv ℝ k H (x,φ' θ)‖≤C*p^k*Real.exp (-c*highPolarEnergy p r s θ):=by
    intro θ hθ k hk
    have hθ0:=hm θ hθ
    have hs0:(θ-Real.pi)∈Icc (-(Real.pi/2)) (Real.pi/2):=
      ⟨hl.trans hθ0.1,hθ0.2.trans hu⟩
    have hEn:=high_polar_seam_energy_le hp (ha.le.trans hr) (ha.le.trans hs) hs0
    rw [sub_add_cancel] at hEn
    apply (hjet _ hθ0 k hk).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left hEn (neg_nonpos.mpr hc.le)
  exact high_morse_fresnel_from_joint_jets H hH hS n x hp ha hc hC hD hr hs hl' hlu' hu' hL
    hφ' hJ' hord hJbound hClosed hSupp hSect' hjet'

#print axioms high_polar_seam_energy_difference
#print axioms high_polar_seam_energy_le
#print axioms high_zero_seam_morse_fresnel
end Wigner.Opposing.Tube
