module
public import WignerOpposingTubeMiddleTemporalUnitDot
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

@[expose] public section

/-! Integrating the fixed-angle temporal estimate. This is an actual
L² estimate on the unnormalized angular integral, not a pointwise
bound on the time-integrated kernel. Only compact support and
continuity are used to justify Cauchy-Schwarz and Fubini. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Set MeasureTheory Filter
open Flandrin.OpposingCutoff Flandrin.OpposingTemporal
open scoped Interval ComplexConjugate InnerProductSpace Topology
attribute [local instance] Measure.Subtype.measureSpace

theorem tube_angular_interval_restrict_dot (F : ℝ→ℂ) {T : ℝ} (hT : 0≤T) :
    (∫ θ in (0:ℝ)..T,F θ)=∫ θ in Icc (0:ℝ) T,F θ := by
  rw [intervalIntegral.integral_of_le hT,integral_Icc_eq_integral_Ioc]

/-- A uniform fixed-angle L² estimate integrates with the true angular
length. The proof uses the square of the L² norm and Fubini on the
bounded θ-by-output-energy rectangle. -/
theorem tube_angular_ltwo_integral_dot
    {F : ℝ→ℝ→ℂ} (hF : Continuous (Function.uncurry F))
    {c d T B : ℝ} (hT : 0≤T) (hB : 0≤B)
    (hS : ∀ θ t,t∉Icc c d→F θ t=0)
    (hL2 : ∀ θ∈Icc (0:ℝ) T,ltwo (F θ)≤B) :
    MemLp (fun t=>∫ θ in (0:ℝ)..T,F θ t) 2 ∧
      ltwo (fun t=>∫ θ in (0:ℝ)..T,F θ t)≤T*B := by
  let ν : Measure ℝ := volume.restrict (Icc (0:ℝ) T)
  let μ : Measure ℝ := volume.restrict (Icc c d)
  haveI : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  haveI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  let A := fun t=>∫ θ in (0:ℝ)..T,F θ t
  have hA : Continuous A :=
    continuous_interval (F:=fun t θ=>F θ t) (hF.comp continuous_swap) 0 T
  have hAs (t : ℝ) (ht : t∉Icc c d) : A t=0 := by
    simp [A,hS _ t ht]
  have hAc : HasCompactSupport A := HasCompactSupport.intro isCompact_Icc hAs
  refine ⟨hA.memLp_of_hasCompactSupport hAc,?_⟩
  have hν : ∫ _ : ℝ,(1:ℝ) ∂ν=T := by
    rw [integral_const]
    simp [ν,measureReal_def,Measure.restrict_apply_univ,Real.volume_Icc,hT]
  have hAeq (t : ℝ) : A t=∫ θ,F θ t ∂ν := tube_angular_interval_restrict_dot _ hT
  have hpoint (t : ℝ) : ‖A t‖^2≤T*(∫ θ,‖F θ t‖^2 ∂ν) := by
    have htF : Continuous (fun θ=>F θ t) :=
      hF.comp (continuous_id.prodMk continuous_const)
    obtain ⟨C,hC⟩:= (isCompact_Icc (a:=(0:ℝ)) (b:=T)).exists_bound_of_continuousOn
      htF.continuousOn
    have hm : MemLp (fun θ=>‖F θ t‖) (ENNReal.ofReal 2) ν := by
      apply MemLp.of_bound htF.norm.aestronglyMeasurable C
      filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Icc] with θ hθ
      simpa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using hC θ hθ
    have h1 : MemLp (fun _ : ℝ=>(1:ℝ)) (ENNReal.ofReal 2) ν:=memLp_const 1
    have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all _ (fun _=>norm_nonneg _)) (ae_of_all _ (fun _=>zero_le_one)) hm h1
    have hn : ‖A t‖≤Real.sqrt (∫ θ,‖F θ t‖^2 ∂ν)*Real.sqrt T := by
      rw [hAeq]
      refine (norm_integral_le_integral_norm _).trans ?_
      simpa only [mul_one,Real.one_rpow,Real.sqrt_eq_rpow,Real.rpow_ofNat,one_pow,hν] using hCS
    have hh := pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [mul_pow,Real.sq_sqrt (integral_nonneg (fun _=>sq_nonneg _)),
      Real.sq_sqrt hT,mul_comm] at hh
    exact hh
  let G := fun p : ℝ×ℝ=>‖F p.1 p.2‖^2
  have hG : Continuous G:=hF.norm.pow 2
  have hGi : Integrable G (ν.prod μ) := by
    dsimp only [ν,μ]
    rw [Measure.prod_restrict]
    exact hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hAi : Integrable (fun t=>‖A t‖^2) μ :=
    (hA.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hL2sq (θ : ℝ) (hθ : θ∈Icc (0:ℝ) T) : (∫ t,‖F θ t‖^2 ∂μ)≤B^2 := by
    have he : (∫ t,‖F θ t‖^2 ∂μ)=(ltwo (F θ))^2 := by
      rw [ltwo_sq]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun t ht=>by simp [hS θ t ht])
    rw [he]
    exact pow_le_pow_left₀ (ltwo_nonneg _) (hL2 θ hθ) 2
  have hwhole : (∫ t,‖A t‖^2 ∂μ)≤(T*B)^2 := by
    calc
      _ ≤ ∫ t,T*(∫ θ, G (θ,t) ∂ν) ∂μ :=
        integral_mono hAi (hGi.integral_prod_right.const_mul T) hpoint
      _ = T*(∫ θ,∫ t,G (θ,t) ∂μ ∂ν) := by
        rw [integral_const_mul,←integral_integral_swap (f:=fun θ t=>G (θ,t)) hGi]
      _ ≤ T*(∫ _ : ℝ,B^2 ∂ν) := by
        apply mul_le_mul_of_nonneg_left _ hT
        apply integral_mono_ae hGi.integral_prod_left (integrable_const _)
        filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Icc] with θ hθ
        exact hL2sq θ hθ
      _ = (T*B)^2 := by
        rw [integral_const]
        simp [ν,measureReal_def,Measure.restrict_apply_univ,Real.volume_Icc,hT]
        <;> ring
  have he : (∫ t,‖A t‖^2 ∂μ)=(∫ t,‖A t‖^2) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht=>by simp [hAs t ht])
  rw [he] at hwhole
  change Real.sqrt (∫ t,‖A t‖^2)≤T*B
  exact (Real.sqrt_le_sqrt hwhole).trans_eq (Real.sqrt_sq (mul_nonneg hT hB))

theorem tube_angular_wave_ltwo_dot (n θ : ℝ) (F : ℝ→ℂ) :
    ltwo (fun t=>wave (-n*θ)*F t)=ltwo F := by
  simp [ltwo,norm_mul]

/-- A continuous angle-parametrized kernel gives a jointly continuous
output for every actual L² input. This does not assume pointwise
continuity of the L² representative. -/
theorem tube_angular_kernel_output_continuous_dot {a b : ℝ}
    {K : ℝ→ℝ→ℝ→ℂ}
    (hK : Continuous (fun p : (ℝ×ℝ)×ℝ=>K p.1.1 p.1.2 p.2))
    (f : energy a b) :
    Continuous (fun p : ℝ×ℝ=>applyKernel (K p.1) f p.2) := by
  let k : C((ℝ×ℝ)×Icc a b,ℂ) :=
    ⟨fun p=>conj (K p.1.1 p.1.2 p.2),Complex.conjCLE.continuous.comp
      (hK.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))⟩
  haveI : IsFiniteMeasureOnCompacts (volume : Measure (Icc a b)) :=
    IsFiniteMeasureOnCompacts.comap' (volume : Measure ℝ) continuous_subtypeVal
      (MeasurableEmbedding.subtypeVal measurableSet_Icc)
  let J:=ContinuousMap.toLp (E:=ℂ) 2 (volume : Measure (Icc a b)) ℂ
  let G := fun p : ℝ×ℝ=>J (k.curry p)
  have hG : Continuous G:=J.continuous.comp k.curry.continuous
  have he : (fun p : ℝ×ℝ=>applyKernel (K p.1) f p.2)=fun p=>⟪G p,f⟫_ℂ := by
    funext p
    rw [applyKernel,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) volume (k.curry p)] with w hw
    rw [RCLike.inner_apply',show G p w=conj (K p.1 p.2 w) from hw,starRingEnd_self_apply]
  rw [he]
  exact hG.inner continuous_const

/-- Fubini with the actual finite interval input and angular measure.
The kernel is continuous, whereas f is only an L² class: on the
compact input interval it is L¹, so the weighted product is integrable. -/
theorem tube_angular_kernel_apply_dot {a b T : ℝ} (hT : 0≤T)
    {K : ℝ→ℝ→ℝ→ℂ}
    (hK : Continuous (fun p : (ℝ×ℝ)×ℝ=>K p.1.1 p.1.2 p.2))
    (f : energy a b) (t : ℝ) :
    applyKernel (fun t w=>∫ θ in (0:ℝ)..T,K θ t w) f t=
      ∫ θ in (0:ℝ)..T,applyKernel (K θ) f t := by
  let ν : Measure ℝ:=volume.restrict (Icc (0:ℝ) T)
  let μ : Measure (Icc a b):=volume
  haveI : IsFiniteMeasure ν:=by dsimp [ν]; infer_instance
  haveI : IsFiniteMeasureOnCompacts μ :=
    IsFiniteMeasureOnCompacts.comap' (volume : Measure ℝ) continuous_subtypeVal
      (MeasurableEmbedding.subtypeVal measurableSet_Icc)
  haveI : IsFiniteMeasure μ:=by infer_instance
  have hf : Integrable (fun w : Icc a b=>f w) μ :=
    memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent (by norm_num))
  let k := fun p : ℝ×Icc a b=>K p.1 t p.2
  have hk : Continuous k := hK.comp (by
    change Continuous (fun p : ℝ×Icc a b=>((p.1,t),(p.2:ℝ)))
    fun_prop)
  obtain ⟨C,hC⟩:=((isCompact_Icc (a:=(0:ℝ)) (b:=T)).prod (isCompact_univ : IsCompact (univ : Set (Icc a b)))).exists_bound_of_continuousOn
    hk.continuousOn
  have hi : Integrable (fun p : ℝ×Icc a b=>k p*f p.2) (ν.prod μ) := by
    apply ((hf.norm.comp_snd ν).const_mul C).mono'
      (hk.aestronglyMeasurable.mul ((Lp.stronglyMeasurable f).comp_measurable measurable_snd).aestronglyMeasurable)
    have hv : ∀ᵐ p : ℝ×Icc a b ∂ν.prod μ,p.1∈Icc (0:ℝ) T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Icc)
    filter_upwards [hv] with p hp
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_right (hC p ⟨hp,mem_univ _⟩) (norm_nonneg _)
  simp only [applyKernel,tube_angular_interval_restrict_dot _ hT]
  simp_rw [←integral_mul_const]
  exact (integral_integral_swap (f:=fun θ w=>k (θ,w)*f w) hi).symm

#print axioms tube_angular_interval_restrict_dot
#print axioms tube_angular_ltwo_integral_dot
#print axioms tube_angular_wave_ltwo_dot
#print axioms tube_angular_kernel_output_continuous_dot
#print axioms tube_angular_kernel_apply_dot
end Wigner.Opposing.Tube
end
