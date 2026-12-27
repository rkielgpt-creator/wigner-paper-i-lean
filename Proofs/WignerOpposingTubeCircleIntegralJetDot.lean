module
public import WignerOpposingTubePeriodicIBPJetDot
public import Mathlib.Analysis.Calculus.ParametricIntegral
@[expose] public section

/-! Actual differentiation of the angular integral on the finite
period interval, ordinary free Fréchet derivatives. All integrability
is supplied by compactness; no differentiated oscillatory integral
bound is assumed. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory Metric
open scoped ContDiff Interval BigOperators Topology

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Same literal parameter slice evaluated in the checked Fresnel
source; explicit here to avoid importing legacy angular modules
into the modern periodic proof graph. -/
abbrev tubeCircleJointSlice (F:E×ℝ→ℂ) (n:ℕ) (x:E) (θ:ℝ) (m:Fin n→E):ℂ :=
  (iteratedFDeriv ℝ n F (x,θ)) (fun j=>(m j,0))

theorem tube_circle_joint_slice_norm_le (F:E×ℝ→ℂ) (n:ℕ) (x:E) (θ:ℝ) (m:Fin n→E):
    ‖tubeCircleJointSlice F n x θ m‖≤‖iteratedFDeriv ℝ n F (x,θ)‖*(∏ j,‖m j‖):=by
  unfold tubeCircleJointSlice
  simpa only [Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _)] using
    (iteratedFDeriv ℝ n F (x,θ)).le_opNorm (fun j=>(m j,(0:ℝ)))

def tubeCircleIntegral (F:E×ℝ→ℂ) (x:E):ℂ:=
  ∫θ in 0..2*Real.pi,F (x,θ)

theorem tubeCircleIntegral_smooth {F:E×ℝ→ℂ} (hF:ContDiff ℝ ∞ F):
    ContDiff ℝ ∞ (tubeCircleIntegral F):=by
  have h:=ContDiff.parametric_integral (𝕜:=ℝ) (f:=fun (x:E) (θ:ℝ)=>F (x,θ)) (n:=⊤)
    (μ:=(volume:Measure ℝ))
    (k:=Icc (0:ℝ) (2*Real.pi)) (s₀:=Icc (0:ℝ) (2*Real.pi))
    isCompact_Icc Subset.rfl measure_Icc_lt_top.ne hF
  have he:tubeCircleIntegral F=fun x=>∫θ in Icc (0:ℝ) (2*Real.pi),F (x,θ):=by
    funext x
    unfold tubeCircleIntegral
    rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*Real.pi),
      integral_Icc_eq_integral_Ioc]
  rw [he]
  exact h

variable [ProperSpace E]

theorem tubeCircleIntegral_differentiate (F:E×ℝ→ℂ) (hF:ContDiff ℝ ∞ F)
    (n:ℕ) (x:E) (m:Fin n→E):
    iteratedFDeriv ℝ n (tubeCircleIntegral F) x m=
      ∫θ in 0..2*Real.pi,tubeCircleJointSlice F n x θ m:=by
  let K:=Icc (0:ℝ) (2*Real.pi)
  let U:=ball x 1
  let G:E→ℂ:=fun y=>∫ θ in K,F (y,θ)
  have hK:IsCompact K:=isCompact_Icc
  have hPC:IsCompact (closedBall x 1×ˢ K):=(isCompact_closedBall x 1).prod hK
  have hbnd (i:ℕ):∃ C:ℝ,∀ p∈closedBall x 1×ˢ K,‖iteratedFDeriv ℝ i F p‖≤C:=
    hPC.exists_bound_of_continuousOn ((hF.continuous_iteratedFDeriv (m:=i) (by simp)).continuousOn)
  choose C hC using hbnd
  have hT:=hasFTaylorSeriesUpToOn_setIntegral_of_le_const
    (𝕜:=ℝ) (F:=fun (y:E) (v:ℝ)=>F (y,v)) (n:=(n:ℕ∞ω))
    (μ:=volume) (s:=U) (t:=K) (C:=C) (p:=ftaylorSeries ℝ F)
    isOpen_ball hK.isSeparable hK.measurableSet measure_Icc_lt_top.ne
    (((hF.of_le (by simp : (n:ℕ∞ω)≤∞)).ftaylorSeries).hasFTaylorSeriesUpToOn _)
    (fun y hy v hv i _=>hC i (y,v) ⟨ball_subset_closedBall hy,hv⟩)
  have hx:x∈U:=by simp [U]
  have hEq:=hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (m:=n) (by simp)
    isOpen_ball.uniqueDiffOn hx
  have hG:ContDiffOn ℝ n G U:=hT.contDiffOn
  have hGAt:ContDiffAt ℝ n G x:=hG.contDiffAt (isOpen_ball.mem_nhds hx)
  have hwithin:iteratedFDerivWithin ℝ n G U x=iteratedFDeriv ℝ n G x:=
    iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ball.uniqueDiffOn hGAt hx
  have hGG:G=tubeCircleIntegral F:=by
    funext y
    unfold G tubeCircleIntegral K
    rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*Real.pi),integral_Icc_eq_integral_Ioc]
  have hInt:Integrable (fun v:ℝ=>(iteratedFDeriv ℝ n F (x,v)).compContinuousLinearMap
      (fun _=>ContinuousLinearMap.inl ℝ E ℝ)) (volume.restrict K):=by
    apply ContinuousOn.integrableOn_compact hK
    exact ((ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ :Fin n=>ContinuousLinearMap.inl ℝ E ℝ)).continuous.comp
      ((hF.continuous_iteratedFDeriv (m:=n) (by simp)).comp (by fun_prop))).continuousOn
  rw [←hGG,←hwithin,←hEq]
  change (∫v in K,(iteratedFDeriv ℝ n F (x,v)).compContinuousLinearMap
    (fun _=>ContinuousLinearMap.inl ℝ E ℝ)) m=_
  rw [ContinuousMultilinearMap.integral_apply hInt,
    intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*Real.pi),←integral_Icc_eq_integral_Ioc]
  simp only [tubeCircleJointSlice,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.inl_apply,K]

theorem tubeCircleIntegral_jet_le (F:E×ℝ→ℂ) (hF:ContDiff ℝ ∞ F)
    (n:ℕ) (x:E) {C:ℝ} (hC:0≤C)
    (hJ:∀θ∈Icc (0:ℝ) (2*Real.pi),‖iteratedFDeriv ℝ n F (x,θ)‖≤C):
    ‖iteratedFDeriv ℝ n (tubeCircleIntegral F) x‖≤2*Real.pi*C:=by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  rw [tubeCircleIntegral_differentiate F hF n x m]
  have h:=intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun θ=>tubeCircleJointSlice F n x θ m) (C:=C*(∏ j,‖m j‖))
    (a:=0) (b:=2*Real.pi) (fun θ hθ=>by
      rw [uIoc_of_le (by positivity : (0:ℝ)≤2*Real.pi)] at hθ
      exact (tube_circle_joint_slice_norm_le F n x θ m).trans
        (mul_le_mul_of_nonneg_right (hJ θ ⟨hθ.1.le,hθ.2⟩) (by positivity)))
  simpa [abs_of_nonneg (by positivity : 0≤2*Real.pi),mul_assoc,mul_left_comm,mul_comm] using h

/-- N=24 suffices for every ordinary derivative order ≤10 in the
original temporal Packet. This is precisely the manuscript's
p^k(κ/p²)^{-2} arithmetic, with |L|≥p². -/
theorem tube_nonstationary_scale_decay {p A:ℝ} (hp:1≤p) (hA:p^2≤A)
    {k:ℕ} (hk:k≤10):
    (A⁻¹)^24*(p^(k+24)*A^k)≤p^k*(p^2/A)^2:=by
  have hp0:0<p:=zero_lt_one.trans_le hp
  have hA0:0<A:=lt_of_lt_of_le (sq_pos_of_pos hp0) hA
  have hpow:p^20≤A^(22-k):=calc
    _≤p^(2*(22-k)):=pow_le_pow_right₀ hp (by omega)
    _=(p^2)^(22-k):=by rw [pow_mul]
    _≤_:=pow_le_pow_left₀ (sq_nonneg _) hA _
  have he:A^24=A^(22-k)*A^(k+2):=by rw [←pow_add];congr 1;omega
  have hmul:p^(k+4)*p^20*A^(k+2)≤p^(k+4)*A^24:=calc
    _=p^(k+4)*(p^20*A^(k+2)):=by ring
    _≤p^(k+4)*(A^(22-k)*A^(k+2)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)
    _=_:=by rw [←he]
  rw [inv_pow,inv_mul_eq_div,div_pow,←mul_div_assoc]
  apply (div_le_div_iff₀ (pow_pos hA0 24) (pow_pos hA0 2)).2
  have hp24:p^(k+24)=p^(k+4)*p^20:=by rw [←pow_add]
  have heL:p^(k+24)*A^k*A^2=p^(k+4)*p^20*A^(k+2):=by
    rw [hp24,pow_add]
    ring
  have heR:p^k*(p^2)^2*A^24=p^(k+4)*A^24:=by
    rw [←pow_mul,←pow_add]
  rwa [heL,heR]

#print axioms tube_circle_joint_slice_norm_le
#print axioms tubeCircleIntegral_smooth
#print axioms tubeCircleIntegral_differentiate
#print axioms tubeCircleIntegral_jet_le
#print axioms tube_nonstationary_scale_decay
end Wigner.Opposing.Tube
