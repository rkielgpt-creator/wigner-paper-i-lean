module
public import WignerOpposingTubeScaledFourierDot
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

@[expose] public section

/-! Actual parameter differentiation of the compact Morse amplitude.
The chirp is independent of the parameters after extracting its
critical value, so the fixed-sort derivatives of the Fresnel amplitude
are bounded by the same scaled Fourier L¹ estimate. -/
noncomputable section
namespace Wigner.Opposing.Tube

open scoped BigOperators ContDiff
open Set MeasureTheory Metric Filter

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def tubeJointSlice (H:E×ℝ→ℂ) (n:ℕ) (x:E) (v:ℝ) (m:Fin n→E) : ℂ :=
  (iteratedFDeriv ℝ n H (x,v)) (fun j=>(m j,0))

/-- Restriction of the joint derivative to the parameter directions. -/
theorem tube_joint_slice_deriv (H:E×ℝ→ℂ) (hH:ContDiff ℝ ∞ H)
    (n:ℕ) (x:E) (v:ℝ) :
    iteratedFDeriv ℝ n (fun y=>H (y,v)) x =
      (iteratedFDeriv ℝ n H (x,v)).compContinuousLinearMap
        (fun _=>ContinuousLinearMap.inl ℝ E ℝ) := by
  let G:E×ℝ→ℂ := fun p=>H (p+(0,v))
  have hG:ContDiff ℝ ∞ G := hH.comp (by fun_prop)
  have h:iteratedFDeriv ℝ n (G∘ContinuousLinearMap.inl ℝ E ℝ) x =
      (iteratedFDeriv ℝ n G (ContinuousLinearMap.inl ℝ E ℝ x)).compContinuousLinearMap
        (fun _=>ContinuousLinearMap.inl ℝ E ℝ) :=
    (ContinuousLinearMap.inl ℝ E ℝ).iteratedFDeriv_comp_right hG x (by simp)
  simpa only [G,Function.comp_def,ContinuousLinearMap.inl_apply,Prod.mk_add_mk,
    add_zero,zero_add,iteratedFDeriv_comp_add_right] using h

theorem tube_joint_slice_support (H:E×ℝ→ℂ) (hH:ContDiff ℝ ∞ H)
    {a b:ℝ} (hS:∀x v,v∉Icc a b→H (x,v)=0)
    (n:ℕ) (x:E) (m:Fin n→E) :
    ∀ v∉Icc a b,tubeJointSlice H n x v m=0 := by
  intro v hv
  unfold tubeJointSlice
  have he:=congrArg (fun L:ContinuousMultilinearMap ℝ (fun _ : Fin n=>E) ℂ=>L m)
    (tube_joint_slice_deriv H hH n x v)
  have hzero:(fun y:E=>H (y,v))=fun _=>0 := funext fun y=>hS y v hv
  rw [hzero] at he
  cases n with
  | zero =>
    simpa [iteratedFDeriv_zero_eq_comp] using he.symm
  | succ n =>
    simpa [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)] using he.symm

theorem tube_joint_slice_smooth (H:E×ℝ→ℂ) (hH:ContDiff ℝ ∞ H)
    (n:ℕ) (x:E) (m:Fin n→E) :
    ContDiff ℝ ∞ (fun v=>tubeJointSlice H n x v m) := by
  unfold tubeJointSlice
  have hi:ContDiff ℝ ∞ (iteratedFDeriv ℝ n H) :=
    hH.iteratedFDeriv_right (by simp)
  have hj:ContDiff ℝ ∞ (fun v:ℝ=>iteratedFDeriv ℝ n H (x,v)) :=
    hi.comp (by fun_prop)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n=>E×ℝ) ℂ (fun j=>(m j,(0:ℝ)))).contDiff.comp hj

def tubeJointChirp (H:E×ℝ→ℂ) (L:ℝ) (x:E) : ℂ :=
  ∫ v:ℝ,H (x,v)*tubeGaussianChirp (tubeFresnelB L) v

theorem tube_joint_chirp_smooth (H:E×ℝ→ℂ) (hH:ContDiff ℝ ∞ H)
    (L:ℝ) :
    ContDiff ℝ ∞ (fun p:E×ℝ=>H p*tubeGaussianChirp (tubeFresnelB L) p.2) := by
  apply hH.mul
  unfold tubeGaussianChirp
  have hR:ContDiff ℝ ∞ (fun x:E×ℝ=>(x.2:ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact ((show ContDiff ℝ ∞ (fun _ : E×ℝ=> -tubeFresnelB L) from contDiff_const).mul
    (hR.pow 2)).cexp

theorem tube_joint_slice_chirp (H:E×ℝ→ℂ) (hH:ContDiff ℝ ∞ H)
    (L:ℝ) (n:ℕ) (x:E) (v:ℝ) (m:Fin n→E) :
    tubeJointSlice (fun p:E×ℝ=>H p*tubeGaussianChirp (tubeFresnelB L) p.2)
      n x v m=tubeJointSlice H n x v m*tubeGaussianChirp (tubeFresnelB L) v := by
  let G:=fun p:E×ℝ=>H p*tubeGaussianChirp (tubeFresnelB L) p.2
  let c:=tubeGaussianChirp (tubeFresnelB L) v
  have hG:=tube_joint_chirp_smooth H hH L
  have hG' := tube_joint_slice_deriv G hG n x v
  have hH' := tube_joint_slice_deriv H hH n x v
  have hs:ContDiffAt ℝ n (fun y:E=>H (y,v)) x :=
    ((hH.of_le (by simp)).comp (by fun_prop)).contDiffAt
  have he: (fun y:E=>G (y,v))=fun y=>c • H (y,v) := by
    funext y
    simp [G,c,smul_eq_mul,mul_comm]
  rw [he,iteratedFDeriv_const_smul_apply' hs,hH'] at hG'
  have h:=congrArg (fun T:ContinuousMultilinearMap ℝ (fun _ : Fin n=>E) ℂ=>T m) hG'
  simpa only [tubeJointSlice,G,c,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.smul_apply,ContinuousLinearMap.inl_apply,smul_eq_mul,mul_comm]
      using h.symm

variable [ProperSpace E]

/-- Actual all-order differentiation under the fixed compact Fresnel
integral, evaluating the Fréchet derivative in arbitrary directions.
Compactness supplies the local Taylor-integrability bounds. -/
theorem tube_joint_chirp_differentiate (H:E×ℝ→ℂ) (hH:ContDiff ℝ ∞ H)
    {a b:ℝ} (hS:∀x v,v∉Icc a b→H (x,v)=0)
    (L:ℝ) (n:ℕ) (x:E) (m:Fin n→E) :
    iteratedFDeriv ℝ n (tubeJointChirp H L) x m =
      ∫ v:ℝ,tubeJointSlice H n x v m*tubeGaussianChirp (tubeFresnelB L) v := by
  let G:E×ℝ→ℂ:=fun p=>H p*tubeGaussianChirp (tubeFresnelB L) p.2
  let K:=Icc a b
  let U:=ball x 1
  let F:E→ℂ:=fun y=>∫ v in K,G (y,v)
  have hG:=tube_joint_chirp_smooth H hH L
  have hK:IsCompact K:=isCompact_Icc
  have hPC:IsCompact (closedBall x 1 ×ˢ K):=(isCompact_closedBall x 1).prod hK
  have hbnd (i:ℕ):∃ C:ℝ,∀ p∈closedBall x 1 ×ˢ K,‖iteratedFDeriv ℝ i G p‖≤C :=
    hPC.exists_bound_of_continuousOn
      ((hG.continuous_iteratedFDeriv (m:=i) (by simp)).continuousOn)
  choose C hC using hbnd
  have hT:=hasFTaylorSeriesUpToOn_setIntegral_of_le_const
    (𝕜:=ℝ) (F:=fun (y:E) (v:ℝ)=>G (y,v)) (n:=(n:ℕ∞ω))
    (μ:=volume) (s:=U) (t:=K) (C:=C) (p:=ftaylorSeries ℝ G)
    isOpen_ball hK.isSeparable hK.measurableSet measure_Icc_lt_top.ne
    (((hG.of_le (by simp : (n:ℕ∞ω)≤∞)).ftaylorSeries).hasFTaylorSeriesUpToOn _)
    (fun y hy v hv i _=>hC i (y,v) ⟨ball_subset_closedBall hy,hv⟩)
  have hx:x∈U := by simp [U]
  have hEq:=hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (m:=n) (by simp)
    isOpen_ball.uniqueDiffOn hx
  have hF:ContDiffOn ℝ n F U := hT.contDiffOn
  have hFAt:ContDiffAt ℝ n F x := hF.contDiffAt (isOpen_ball.mem_nhds hx)
  have hwithin:iteratedFDerivWithin ℝ n F U x=iteratedFDeriv ℝ n F x :=
    iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ball.uniqueDiffOn hFAt hx
  have hFF:F=tubeJointChirp H L := by
    funext y
    unfold F tubeJointChirp G
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun v hv=>by rw [hS y v hv,zero_mul])
  have hInt:Integrable (fun v:ℝ=>(iteratedFDeriv ℝ n G (x,v)).compContinuousLinearMap
      (fun _=>ContinuousLinearMap.inl ℝ E ℝ)) (volume.restrict K) := by
    apply ContinuousOn.integrableOn_compact hK
    exact ((ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin n=>ContinuousLinearMap.inl ℝ E ℝ)).continuous.comp
      ((hG.continuous_iteratedFDeriv (m:=n) (by simp)).comp (by fun_prop))).continuousOn
  rw [←hFF,←hwithin,←hEq]
  change (∫ v in K,(iteratedFDeriv ℝ n G (x,v)).compContinuousLinearMap
    (fun _=>ContinuousLinearMap.inl ℝ E ℝ)) m = _
  rw [ContinuousMultilinearMap.integral_apply hInt]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.inl_apply]
  change (∫ v in K,tubeJointSlice G n x v m) = _
  simp_rw [show ∀v,tubeJointSlice G n x v m=
      tubeJointSlice H n x v m*tubeGaussianChirp (tubeFresnelB L) v from
    fun v=>tube_joint_slice_chirp H hH L n x v m]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun v hv=>by rw [tube_joint_slice_support H hH hS n x m v hv,zero_mul])

/-- The actual normalized stationary amplitude. A single derivative
bound is imposed on the compact amplitude's squared L² norm and one
extra angular derivative, not on an already evaluated oscillatory
integral. In §6.5 both are discharged by the physical Gaussian width
and chart derivatives. -/
theorem tube_joint_chirp_scaled_jets (H:E×ℝ→ℂ) (hH:ContDiff ℝ ∞ H)
    {a b:ℝ} (hS:∀x v,v∉Icc a b→H (x,v)=0)
    {p C L:ℝ} (hp:0<p) (hC:0≤C) (hL:L≠0)
    (n:ℕ) (x:E)
    (h0:∀ m:Fin n→E,
      (∫ v:ℝ,‖tubeJointSlice H n x v m‖^2)≤ (C*(∏ j,‖m j‖))^2/p)
    (h1:∀ m:Fin n→E,
      (∫ v:ℝ,‖deriv (fun w=>tubeJointSlice H n x w m) v‖^2)≤
        (C*(∏ j,‖m j‖))^2*p) :
    ‖iteratedFDeriv ℝ n (tubeJointChirp H L) x‖≤
      Real.sqrt (2*Real.pi/|L|)*(C*Real.sqrt (Real.pi*(1+(2*Real.pi)⁻¹^2))) := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  rw [tube_joint_chirp_differentiate H hH hS L n x m]
  let f:=fun v=>tubeJointSlice H n x v m
  have hf:ContDiff ℝ ∞ f:=tube_joint_slice_smooth H hH n x m
  have hs:HasCompactSupport f :=
    HasCompactSupport.intro' isCompact_Icc isClosed_Icc (tube_joint_slice_support H hH hS n x m)
  let A:=hs.toSchwartzMap hf
  have h:=tubeSchwartz_fresnel_uniform A hp (C:=C*(∏ j,‖m j‖))
    (by positivity) hL (h0 m) (h1 m)
  change ‖∫ v,f v*tubeGaussianChirp (tubeFresnelB L) v‖≤_ at h
  calc
    _≤Real.sqrt (2*Real.pi/|L|)*((C*(∏ j,‖m j‖))*Real.sqrt (Real.pi*(1+(2*Real.pi)⁻¹^2))) := h
    _=_ := by ring

#print axioms tube_joint_slice_deriv
#print axioms tube_joint_slice_support
#print axioms tube_joint_slice_chirp
#print axioms tube_joint_chirp_differentiate
#print axioms tube_joint_chirp_scaled_jets
end Wigner.Opposing.Tube
