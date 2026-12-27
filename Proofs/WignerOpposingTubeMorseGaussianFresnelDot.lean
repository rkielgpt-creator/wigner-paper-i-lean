module
public import WignerOpposingTubeParameterizedFresnelDot
public import WignerOpposingTubeAngularWidthDot
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-! Actual directional derivatives and Gaussian width through the joint
Morse coordinate, then the normalized Fresnel integral from §6.5.
The support image can depend on the other parameters. The two squared
L² bounds are consequences of pointwise mixed Fréchet jets, not
assumptions on an already-integrated oscillatory kernel. -/
noncomputable section
namespace Wigner.Opposing.Tube
open scoped ContDiff BigOperators
open Set MeasureTheory

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem tube_joint_slice_norm_le (H:E×ℝ→ℂ) (n:ℕ) (x:E) (v:ℝ) (m:Fin n→E):
    ‖tubeJointSlice H n x v m‖≤‖iteratedFDeriv ℝ n H (x,v)‖*(∏ j,‖m j‖) := by
  unfold tubeJointSlice
  simpa only [Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _)] using
    (iteratedFDeriv ℝ n H (x,v)).le_opNorm (fun j=>(m j,(0:ℝ)))

theorem tube_joint_slice_angular_deriv (H:E×ℝ→ℂ) (hH:ContDiff ℝ ∞ H)
    (n:ℕ) (x:E) (v:ℝ) (m:Fin n→E):
    deriv (fun w=>tubeJointSlice H n x w m) v =
      iteratedFDeriv ℝ (n+1) H (x,v)
        (Fin.cons (0,1) (fun j=>(m j,0))) := by
  let F:E×ℝ→ℂ:=fun y=>iteratedFDeriv ℝ n H y (fun j=>(m j,0))
  have hI:ContDiff ℝ ∞ (iteratedFDeriv ℝ n H):=hH.iteratedFDeriv_right (by simp)
  have hF:ContDiff ℝ ∞ F:=
    (ContinuousMultilinearMap.apply ℝ (fun _ :Fin n=>E×ℝ) ℂ
      (fun j=>(m j,(0:ℝ)))).contDiff.comp hI
  have hline:HasDerivAt (fun w:ℝ=>(x,w)) (0,1) v := by
    exact (hasDerivAt_const v x).prodMk (hasDerivAt_id v)
  have hD:HasDerivAt (fun w:ℝ=>F (x,w)) (fderiv ℝ F (x,v) (0,1)) v:=
    (hF.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt v hline
  change deriv (fun w:ℝ=>F (x,w)) v=_
  rw [hD.deriv]
  symm
  simpa [F,Fin.tail_cons] using
    ((hI.differentiable (by simp)).differentiableAt.iteratedFDeriv_succ_apply_left'
      (m:=Fin.cons (0,1) (fun j=>(m j,0))))

theorem tube_joint_slice_angular_norm_le (H:E×ℝ→ℂ) (hH:ContDiff ℝ ∞ H)
    (n:ℕ) (x:E) (v:ℝ) (m:Fin n→E):
    ‖deriv (fun w=>tubeJointSlice H n x w m) v‖≤
      ‖iteratedFDeriv ℝ (n+1) H (x,v)‖*(∏ j,‖m j‖) := by
  rw [tube_joint_slice_angular_deriv H hH]
  simpa only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,Prod.norm_mk,norm_zero,norm_one,
    max_eq_right zero_le_one,max_eq_left (norm_nonneg _),one_mul] using
    (iteratedFDeriv ℝ (n+1) H (x,v)).le_opNorm (Fin.cons (0,1) (fun j=>(m j,0)))

/-- If the support of a globally smooth compact extension is contained
in the joint chart, its parameter-slice derivatives and the extra
angular derivative vanish off the SAME section of the support. -/
theorem tube_joint_slice_support_closed (H:E×ℝ→ℂ) (hH:ContDiff ℝ ∞ H)
    {S:Set (E×ℝ)} (hS:IsClosed S) (hzero:Function.support H⊆S)
    (x:E) (n:ℕ) (m:Fin n→E) (v:ℝ) (hv:(x,v)∉S) :
    tubeJointSlice H n x v m=0 ∧
      deriv (fun w=>tubeJointSlice H n x w m) v=0 := by
  have hT:tsupport H⊆S:=closure_minimal hzero hS
  have hT' (k:ℕ):iteratedFDeriv ℝ k H (x,v)=0 := by
    by_contra hn
    apply hv
    apply hT
    apply tsupport_iteratedFDeriv_subset (𝕜:=ℝ) (f:=H) k
    exact subset_closure hn
  constructor
  · simp [tubeJointSlice,hT' n]
  · rw [tube_joint_slice_angular_deriv H hH,hT' (n+1)]
    rfl

/-- A chart's angular integration interval maps to an interval whose
endpoints may depend on the parameters. Integrating a supported
function in the image yields the original angular Gaussian width,
using only the upper derivative bound. -/
theorem morse_gaussian_full_L2 {p r s a c K D l u:ℝ} (hp:0<p)
    (ha:0<a) (hc:0<c) (hK:0≤K) (hD:0≤D) (hr:a≤r) (hs:a≤s)
    (hl:0≤l) (hlu:l≤u) (hu:u≤2*Real.pi)
    {φ J:ℝ→ℝ} (hφ:∀θ∈uIcc l u,HasDerivAt φ (J θ) θ)
    (hJ:ContinuousOn J (uIcc l u)) (hφord:φ l≤φ u)
    (hJU:∀θ∈Icc l u,J θ≤D)
    {F:ℝ→ℂ} (hF:Continuous F)
    (hS:∀v∉Icc (φ l) (φ u),F v=0)
    (hbound:∀θ∈Icc l u,‖F (φ θ)‖≤K*Real.exp (-c*highPolarEnergy p r s θ)) :
    (∫ v:ℝ,‖F v‖^2) ≤
      D*K^2*(Real.sqrt (Real.pi/(2*c*(4*a^2/Real.pi^2)))/p) := by
  let G:ℝ→ℂ:=fun θ=>((K*Real.exp (-c*highPolarEnergy p r s θ):ℝ):ℂ)
  have hDsq (θ:ℝ):squareNorm (highD (polarX r) (polarY s θ))=
      (r-s)^2+2*r*s*(1-Real.cos θ):=by
    simp only [squareNorm,highD,polarX,polarY,Fin.sum_univ_four]
    norm_num
    nlinarith only [congrArg (fun t:ℝ=>s^2*t) (Real.cos_sq_add_sin_sq θ)]
  have hG:Continuous G:=by
    unfold G highPolarEnergy
    simp_rw [polar_highP_square,hDsq]
    fun_prop
  have hGn (θ:ℝ):‖G θ‖=K*Real.exp (-c*highPolarEnergy p r s θ):=by
    unfold G
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  let B:=K^2*(Real.sqrt (Real.pi/(2*c*(4*a^2/Real.pi^2)))/p)
  have hB:(∫ θ in 0..2*Real.pi,‖G θ‖^2)≤B:=by
    simpa [B] using high_polar_gaussian_L2 ha hc hp hr hs hK 0 hG
      (fun θ hθ=>by rw [hGn,pow_zero,mul_one])
  have hI:(∫ θ in l..u,‖G θ‖^2)≤B:=by
    apply le_trans _ hB
    apply intervalIntegral.integral_mono_interval hl hlu hu
    · exact Filter.Eventually.of_forall fun _=>sq_nonneg _
    · exact (hG.norm.pow 2).intervalIntegrable _ _
  have hW:(∫ v in φ l..φ u,‖F v‖^2)≤D*B:=by
    apply angular_L2_morse_transfer hlu hD hφ hJ hG hF _ hI
    intro θ hθ
    have hb:=pow_le_pow_left₀ (norm_nonneg _) (hbound θ hθ) 2
    rw [←hGn θ] at hb
    calc
      _ ≤ ‖F (φ θ)‖^2*D:=mul_le_mul_of_nonneg_left (hJU θ hθ) (sq_nonneg _)
      _ ≤ D*‖G θ‖^2:=by rw [mul_comm D];exact mul_le_mul_of_nonneg_right hb hD
  have he:(∫ v:ℝ,‖F v‖^2) = ∫ v in φ l..φ u,‖F v‖^2 :=by
    rw [intervalIntegral.integral_of_le hφord,←integral_Icc_eq_integral_Ioc]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro v hv
    rw [hS v hv,norm_zero,zero_pow (by decide:2≠0)]
  rw [he]
  simpa [B,mul_assoc] using hW

variable [ProperSpace E]

/-- The actual all-order Fresnel bound after zero extension in a joint
Morse chart. For fixed parameters, the chart may have a different image
interval. H's actual mixed derivatives have the Gaussian pointwise
bound at the original angle, which is precisely the estimate supplied
by the physical dressed amplitude theorem. -/
theorem high_morse_fresnel_from_joint_jets (H:E×ℝ→ℂ) (hH:ContDiff ℝ ∞ H)
    {A B:ℝ} (hS:∀x v,v∉Icc A B→H (x,v)=0)
    (n:ℕ) (x:E) {p r s a c C D l u L:ℝ}
    (hp:1≤p) (ha:0<a) (hc:0<c) (hC:0≤C) (hD:0≤D)
    (hr:a≤r) (hs:a≤s) (hl:0≤l) (hlu:l≤u) (hu:u≤2*Real.pi) (hL:L≠0)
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
  intro C₀
  let B₀:=Real.sqrt (Real.pi/(2*c*(4*a^2/Real.pi^2)))
  have hB₀:0≤B₀:=Real.sqrt_nonneg _
  have hCp:0≤C₀:=by dsimp [C₀]; positivity
  have hp0:0<p:=zero_lt_one.trans_le hp
  apply tube_joint_chirp_scaled_jets H hH hS hp0 hCp hL n x
  · intro m
    let F:=fun v=>tubeJointSlice H n x v m
    have hF:Continuous F:=(tube_joint_slice_smooth H hH n x m).continuous
    have hFs (v:ℝ) (hv:v∉Icc (φ l) (φ u)):F v=0:=
      (tube_joint_slice_support_closed H hH hClosed hSupp x n m v
       (fun h=>hv (hSect v h))).1
    have hFj θ (hθ:θ∈Icc l u):‖F (φ θ)‖≤
        (C*p^n*(∏ j,‖m j‖))*Real.exp (-c*highPolarEnergy p r s θ):=by
      apply (tube_joint_slice_norm_le H n x (φ θ) m).trans
      calc
        _ ≤ (C*p^n*Real.exp (-c*highPolarEnergy p r s θ))*(∏ j,‖m j‖):=
          mul_le_mul_of_nonneg_right (hjet θ hθ n (Or.inl rfl)) (by positivity)
        _ = _:=by ring
    have hL:=morse_gaussian_full_L2 hp0 ha hc (K:=C*p^n*(∏ j,‖m j‖))
      (by positivity) hD hr hs hl hlu hu hφ hJ hφord hJU hF hFs hFj
    apply hL.trans_eq
    dsimp [C₀,B₀]
    simp_rw [mul_pow,Real.sq_sqrt (show 0≤D*Real.sqrt
      (Real.pi/(2*c*(4*a^2/Real.pi^2))) by positivity)]
    ring
  · intro m
    let F:=fun v=>deriv (fun w=>tubeJointSlice H n x w m) v
    have hF:Continuous F:=((tube_joint_slice_smooth H hH n x m).continuous_deriv (by simp))
    have hFs (v:ℝ) (hv:v∉Icc (φ l) (φ u)):F v=0:=
      (tube_joint_slice_support_closed H hH hClosed hSupp x n m v
       (fun h=>hv (hSect v h))).2
    have hFj θ (hθ:θ∈Icc l u):‖F (φ θ)‖≤
        (C*p^(n+1)*(∏ j,‖m j‖))*Real.exp (-c*highPolarEnergy p r s θ):=by
      apply (tube_joint_slice_angular_norm_le H hH n x (φ θ) m).trans
      calc
        _ ≤ (C*p^(n+1)*Real.exp (-c*highPolarEnergy p r s θ))*(∏ j,‖m j‖):=
          mul_le_mul_of_nonneg_right (hjet θ hθ (n+1) (Or.inr rfl)) (by positivity)
        _ = _:=by ring
    have hL:=morse_gaussian_full_L2 hp0 ha hc (K:=C*p^(n+1)*(∏ j,‖m j‖))
      (by positivity) hD hr hs hl hlu hu hφ hJ hφord hJU hF hFs hFj
    apply hL.trans_eq
    dsimp [C₀,B₀]
    simp_rw [mul_pow,Real.sq_sqrt (show 0≤D*Real.sqrt
      (Real.pi/(2*c*(4*a^2/Real.pi^2))) by positivity)]
    rw [pow_succ]
    field_simp [hp0.ne'] <;> ring

#print axioms tube_joint_slice_norm_le
#print axioms tube_joint_slice_angular_deriv
#print axioms tube_joint_slice_angular_norm_le
#print axioms tube_joint_slice_support_closed
#print axioms morse_gaussian_full_L2
#print axioms high_morse_fresnel_from_joint_jets
end Wigner.Opposing.Tube
