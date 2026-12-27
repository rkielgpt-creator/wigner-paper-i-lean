module
public import WignerSteinStreetRegularizedAdjugateDot
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
/-! Compact parameter integration by parts for scalar pushforward
translation. The derivative identity is stated in actual parameter
derivatives and is to be discharged by the right tangent matrix of
the physical word; no Haar coordinate Jacobian or parameter-smooth
chart inverse is assumed. -/
noncomputable section
namespace WignerPaperISteinStreet
open MeasureTheory Filter Set Complex
open scoped BigOperators Topology

section CompactParameter
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume:Measure E)]

theorem fderiv_direction_continuous_dot {a:E→ℂ}
    (ha:ContDiff ℝ 1 a) (v:E) :
    Continuous (fun p=>fderiv ℝ a p v) :=
  (ContinuousLinearMap.apply ℝ ℂ v).continuous.comp
    (ha.continuous_fderiv (by norm_num))

/-- Genuine whole Euclidean IBP. Only the differentiated amplitude
needs compact support; the test may be any C¹ function. -/
theorem compactC1_parameter_ibp_dot (a g:E→ℂ) (v:E)
    (ha:ContDiff ℝ 1 a) (hsa:HasCompactSupport a) (hg:ContDiff ℝ 1 g) :
    Integrable (fun p=>a p*fderiv ℝ g p v) volume ∧
    Integrable (fun p=>fderiv ℝ a p v*g p) volume ∧
    (∫ p,a p*fderiv ℝ g p v) = -∫ p,fderiv ℝ a p v*g p := by
  have hda:=fderiv_direction_continuous_dot ha v
  have hdg:=fderiv_direction_continuous_dot hg v
  have hdas:HasCompactSupport (fun p=>fderiv ℝ a p v):=hsa.fderiv_apply ℝ v
  have h1:Integrable (fun p=>a p*fderiv ℝ g p v) volume:=
    (ha.continuous.mul hdg).integrable_of_hasCompactSupport hsa.mul_right
  have h2:Integrable (fun p=>fderiv ℝ a p v*g p) volume:=
    (hda.mul hg.continuous).integrable_of_hasCompactSupport hdas.mul_right
  have h3:Integrable (fun p=>a p*g p) volume:=
    (ha.continuous.mul hg.continuous).integrable_of_hasCompactSupport hsa.mul_right
  exact ⟨h1,h2,integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h2 h1 h3
    (fun p _=>(ha.contDiffAt.differentiableAt (by norm_num)))
    (fun p _=>(hg.contDiffAt.differentiableAt (by norm_num)))⟩

theorem compactC1_parameter_ibp_bound_dot (a g:E→ℂ) (v:E)
    (ha:ContDiff ℝ 1 a) (hsa:HasCompactSupport a) (hg:ContDiff ℝ 1 g)
    {M:ℝ} (hM:0≤M) (hb:∀ p,‖g p‖≤M) :
    ‖∫ p,a p*fderiv ℝ g p v‖≤M*(∫ p,‖fderiv ℝ a p v‖) := by
  obtain ⟨_,h2,he⟩:=compactC1_parameter_ibp_dot a g v ha hsa hg
  have hd:Integrable (fun p=>fderiv ℝ a p v) volume:=
    (fderiv_direction_continuous_dot ha v).integrable_of_hasCompactSupport (hsa.fderiv_apply ℝ v)
  rw [he,norm_neg]
  calc
    _ ≤ ∫ p,‖fderiv ℝ a p v*g p‖:=norm_integral_le_integral_norm _
    _ ≤ ∫ p,M*‖fderiv ℝ a p v‖:=by
      apply integral_mono h2.norm (hd.norm.const_mul M)
      intro p
      change ‖fderiv ℝ a p v * g p‖ ≤ M * ‖fderiv ℝ a p v‖
      rw [norm_mul,mul_comm M]
      exact mul_le_mul_of_nonneg_left (hb p) (norm_nonneg _)
    _ = _ := integral_const_mul M _

/-- Differentiate an actual compact parameter integral in the
translation parameter. The compact set is the support of the
amplitude; no global derivative bound is assumed. -/
theorem compact_weighted_parameter_derivative_dot (a:E→ℂ) (F:ℝ→E→ℂ)
    (ha:ContDiff ℝ 1 a) (hsa:HasCompactSupport a)
    (hF:ContDiff ℝ 1 (Function.uncurry F)) (t:ℝ) :
    HasDerivAt (fun s=>∫ p,a p*F s p) (∫ p,a p*deriv (fun s=>F s p) t) t := by
  let K:=tsupport a
  let G:=fun s p=>a p*F s p
  have hK:IsCompact K:=hsa
  have hG:ContDiff ℝ 1 (Function.uncurry G):=
    (ha.comp contDiff_snd).mul hF
  have hjoint : ContDiffOn ℝ 1 (Function.uncurry G) (Set.univ×ˢ K):=hG.contDiffOn
  have h0 : ContinuousOn (Function.uncurry G) (Set.univ×ˢ K):=hjoint.continuousOn
  have h1 (p:E) (_:p∈K) : DifferentiableOn ℝ (fun s=>G s p) Set.univ := by
    have hC:ContDiff ℝ 1 (fun s:ℝ=>G s p):=
      hG.comp (contDiff_id.prodMk contDiff_const)
    exact hC.differentiable (by norm_num) |>.differentiableOn
  have hd0:=ContDiffOn.fderiv_left (𝕜:=ℝ) (n:=0) isOpen_univ hjoint
  have hd:ContinuousOn
      (fun z:ℝ×E=>fderiv ℝ (fun s=>G s z.2) z.1) (Set.univ×ˢ K):=
    hd0.continuousOn
  have H:=hasFDerivAt_integral_of_continuousOn_fderiv (𝕜:=ℝ) (μ:=volume)
    (F:=G) (x₀:=t) (u:=Set.univ) (k:=K) (s:=K) Filter.univ_mem
    hK hK.measurableSet hK.measure_lt_top.ne Set.Subset.rfl h0 h1 hd
  have hKdiff:ContinuousOn (fun p:E=>fderiv ℝ (fun s=>G s p) t) K:=
    hd.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun p hp=>⟨Set.mem_univ _,hp⟩)
  have hint:Integrable (fun p:E=>fderiv ℝ (fun s=>G s p) t) (volume.restrict K):=
    hKdiff.integrableOn_of_subset_isCompact hK hK.measurableSet Set.Subset.rfl hK.measure_lt_top.ne
  have he0 : (fun s=>∫ p in K,G s p)=(fun s=>∫ p,a p*F s p) := by
    funext s
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun p hp=>by simp [G,image_eq_zero_of_notMem_tsupport hp])
  have he1 (p:E): (fderiv ℝ (fun s=>G s p) t) 1=a p*deriv (fun s=>F s p) t := by
    change deriv (fun s=>a p*F s p) t=_
    have hC:ContDiff ℝ 1 (fun s:ℝ=>F s p):=
      hF.comp (contDiff_id.prodMk contDiff_const)
    exact ((hC.differentiable (by norm_num) t).hasDerivAt.const_mul (a p)).deriv
  have H':=H.hasDerivAt
  rw [he0,ContinuousLinearMap.integral_apply hint] at H'
  simp_rw [he1] at H'
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun p hp=>by simp [image_eq_zero_of_notMem_tsupport hp])] at H'

/-- Actual compact parameter derivative identity controls translated
test differences by the sum of IBP costs. This theorem is the
analytic part of regularized determinant TV smoothing. -/
theorem compact_parameter_translation_bound_dot {m:ℕ}
    (a:E→ℂ) (b:Fin m→E→ℂ) (v:Fin m→E) (F:ℝ→E→ℂ)
    (ha:ContDiff ℝ 1 a) (hsa:HasCompactSupport a)
    (hb:∀ j,ContDiff ℝ 1 (b j)) (hsb:∀ j,HasCompactSupport (b j))
    (hF:ContDiff ℝ 1 (Function.uncurry F))
    (he:∀ t p,a p*deriv (fun s=>F s p) t=∑ j,b j p*fderiv ℝ (F t) p (v j))
    {M t:ℝ} (hM:0≤M) (ht:0≤t)
    (hbound:∀ s p,‖F s p‖≤M) :
    ‖(∫ p,a p*F t p)-(∫ p,a p*F 0 p)‖≤
      t*(M*∑ j,∫ p,‖fderiv ℝ (b j) p (v j)‖) := by
  let I:=fun s=>∫ p,a p*F s p
  let D:=fun s=>∫ p,a p*deriv (fun y=>F y p) s
  have hD (s:ℝ):HasDerivAt I (D s) s:=
    compact_weighted_parameter_derivative_dot a F ha hsa hF s
  have hC (s:ℝ):ContDiff ℝ 1 (F s):=
    hF.comp (contDiff_const.prodMk contDiff_id)
  have hbnd (s:ℝ):‖D s‖≤M*∑ j,∫ p,‖fderiv ℝ (b j) p (v j)‖ := by
    unfold D
    simp_rw [he]
    rw [integral_finsetSum]
    · apply (norm_sum_le _ _).trans
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _=>
        compactC1_parameter_ibp_bound_dot (b j) (F s) (v j) (hb j) (hsb j)
          (hC s) hM (hbound s)
    · intro j _
      exact (compactC1_parameter_ibp_dot (b j) (F s) (v j)
        (hb j) (hsb j) (hC s)).1
  have hh:=norm_image_sub_le_of_norm_deriv_le_segment'
    (f:=I) (f':=D) (a:=0) (b:=t)
    (fun s _=>(hD s).hasDerivWithinAt)
    (fun s _=>hbnd s) t (Set.mem_Icc.mpr ⟨ht,le_rfl⟩)
  simpa [I,mul_comm] using hh

end CompactParameter
#print axioms compactC1_parameter_ibp_dot
#print axioms compactC1_parameter_ibp_bound_dot
#print axioms compact_weighted_parameter_derivative_dot
#print axioms compact_parameter_translation_bound_dot
end WignerPaperISteinStreet
