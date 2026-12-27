module
public import EndpointMixture
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

/-! Compact localization of the Gaussian center variable is continuous
in the full Schwartz topology. We differentiate translates and bound
their differences by the next derivative, placing all position weights
on the fixed multiplier. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Real MeasureTheory Set Filter Topology Wigner.Fock Wigner.Oval
open scoped SchwartzMap

private theorem translatedPacket_zero {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    ⇑(modPacket σ y 0) = fun t => modPacket σ 0 0 (t-y) := by
  let C := (√σ:ℂ)⁻¹ * mixtureConstant
  have hC : C ≠ 0 := mul_ne_zero (by positivity) mixtureConstant_ne_zero
  have h (t : ℝ) : (fun x => smoothingKernel σ (x-t)) =
      (fun x => C * modPacket σ t 0 x) := by
    apply MeasureTheory.Measure.eq_of_ae_eq (μ := (volume : Measure ℝ)) _ (by fun_prop) (by fun_prop)
    let v := (modPacket σ t 0).toLp 2 (volume : Measure ℝ)
    have he : translatedKernel σ t = C • v := by
      rw [translatedKernel_packet hσ,smul_smul]
    filter_upwards [translatedKernel_ae σ t,Lp.coeFn_smul C v,
      (modPacket σ t 0).coeFn_toLp two_ne_zero volume] with x hx hs hv
    change v x = _ at hv
    rw [← hx,he,hs,Pi.smul_apply,hv,smul_eq_mul]
  funext x
  apply mul_left_cancel₀ hC
  have h1 := congrFun (h y) x
  have h2 := congrFun (h 0) (x-y)
  simp only [sub_zero] at h2
  exact h1.symm.trans h2

private theorem endpoint_translate_derivative (g : 𝓢(ℝ,ℂ)) (j : ℕ) (t y a : ℝ) :
    ‖iteratedDeriv j g (t-y) - iteratedDeriv j g (t-a)‖ ≤
        SchwartzMap.seminorm ℂ 0 (j+1) g * ‖y-a‖ := by
  have hh (x : ℝ) (_ : x ∈ (univ : Set ℝ)) :
      ‖deriv (iteratedDeriv j g) x‖ ≤ SchwartzMap.seminorm ℂ 0 (j+1) g := by
    rw [← iteratedDeriv_succ]
    simpa using SchwartzMap.le_seminorm' ℂ 0 (j+1) g x
  have hi := (convex_univ (𝕜:=ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (ContDiff.differentiable_iteratedDeriv' j (g.smooth (j+1))) x)
    hh (mem_univ (t-a)) (mem_univ (t-y))
  rwa [show t-y-(t-a) = -(y-a) by ring,norm_neg] at hi

private theorem endpoint_weighted_difference (χ g : 𝓢(ℝ,ℂ)) (k n : ℕ)
    (t y a : ℝ) :
    |t|^k * ‖iteratedDeriv n (fun x => χ x * (g (x-y) - g (x-a))) t‖ ≤
      (∑ i ∈ Finset.range (n+1), (n.choose i:ℝ) *
        SchwartzMap.seminorm ℂ k i χ * SchwartzMap.seminorm ℂ 0 (n-i+1) g) * ‖y-a‖ := by
  have hd (j : ℕ) (p : ℝ) : ContDiffAt ℝ j (fun x => g (x-p)) t :=
    ((g.smooth j).comp (contDiff_id.sub contDiff_const)).contDiffAt
  rw [iteratedDeriv_fun_mul (χ.smooth n).contDiffAt ((hd n y).sub (hd n a))]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ |t|^k)).trans ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [iteratedDeriv_fun_sub (hd (n-i) y) (hd (n-i) a),
    iteratedDeriv_comp_sub_const,iteratedDeriv_comp_sub_const,norm_mul,norm_mul,
    Complex.norm_natCast,← mul_assoc, mul_left_comm (|t|^k) (n.choose i:ℝ),mul_assoc
      ((n.choose i:ℝ) * SchwartzMap.seminorm ℂ k i χ)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm' ℂ k i χ t)
      (by positivity)) (endpoint_translate_derivative g (n-i) t y a) (norm_nonneg _) (by positivity)

theorem endpointPacket_schwartz_continuous {I : Set ℝ} (χ : EndpointTestsDot I)
    {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun y => (endpointPacket χ σ y 0).val) := by
  let g := modPacket σ 0 0
  apply continuous_iff_continuousAt.mpr
  intro a
  rw [ContinuousAt, (schwartz_withSeminorms ℂ ℝ ℂ).tendsto_nhds]
  intro ⟨k,n⟩ ε hε
  let C := ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ) *
    SchwartzMap.seminorm ℂ k i χ.val * SchwartzMap.seminorm ℂ 0 (n-i+1) g
  have hC : 0 ≤ C := by unfold C; positivity
  have ht : Tendsto (fun y => C * ‖y-a‖) (𝓝 a) (𝓝 0) := by
    simpa using (show Continuous (fun y => C * ‖y-a‖) by fun_prop).tendsto a
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with y hy
  refine lt_of_le_of_lt ?_ hy
  apply SchwartzMap.seminorm_le_bound' ℂ k n _ (by positivity)
  intro t
  have heq : ⇑((endpointPacket χ σ y 0).val - (endpointPacket χ σ a 0).val) =
      fun t => χ.val t * (g (t-y)-g (t-a)) := by
    funext x
    simp only [sub_apply,endpointPacket,endpointClip_apply,mul_sub]
    rw [translatedPacket_zero hσ y,translatedPacket_zero hσ a]
  rw [heq]
  exact endpoint_weighted_difference _ g k n t y a

#print axioms endpointPacket_schwartz_continuous
end Wigner.NegativeCorrection
