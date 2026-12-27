module
public import OpposingExtGaussian

@[expose] public section
noncomputable section
namespace Flandrin.OpposingShell
open MeasureTheory Real Set InverseCutoff OpposingGlobal OpposingGlobal.Swap OpposingCutoff.Small
open Wigner.Opposing.Tube OpposingTemporal.Stationary.Low
open scoped ComplexConjugate ComplexInnerProductSpace

theorem exterior_major {e M q l L c : ℝ} {j : ℕ} {χ : ℝ → ℝ}
    (hM : 1 ≤ M) (hq : 0 < q) (hq' : 2*q ≤ 1) (hMq : 1 ≤ M*q)
    (hc : 0 < c) (hc' : c ≤ 1/24) (hj : j ≤ 2) (hχ : Continuous χ)
    (hs : tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e))) :
    let m := actualShell e M (1/2) l L c (fun τ => retainedCut (τ/l)) q
    ∃ W : ℝ × ℝ → ℝ, Integrable W volume ∧ ∀ᵐ p ∂volume, ∀ X Y : Four,
      ‖exteriorKernel e M q j χ m X Y p‖ ≤ W p * wideDecay X * wideDecay Y := by
  intro m
  have hM' := zero_lt_one.trans_le hM
  have hψ : Continuous (fun τ : ℝ => retainedCut (τ/l)) :=
    retained_cut_smooth.continuous.comp (show Continuous (fun τ : ℝ => τ/l) by fun_prop)
  have hm : LowMask (paperB e) q 1 m :=
    actualShell_low hq hq' hc (by linarith) (by linarith) hψ (fun _ => retained_cut_range _)
  obtain ⟨C,hC,hu⟩ := lowWeight_bound hj hχ hs
  let D := C * (q^2)⁻¹ * exteriorCost (exteriorRate (shearB e))
  have hi : IntegrableOn (fun _ => D) (Function.support m) volume :=
    (integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_ne_top).mono_set
      (hm.subset (paperB_pos e) hq (by linarith) le_rfl)
  refine ⟨(Function.support m).indicator (fun _ => D),
    hi.integrable_indicator (measurableSet_support hm.measurable),?_⟩
  filter_upwards with p
  intro X Y
  by_cases h : p ∈ Function.support m
  · rw [indicator_of_mem h,exteriorKernel,norm_mul]
    obtain ⟨hz,ht,hg⟩ := actualShell_support hq hq' hc (by linarith)
      (show actualShell e M (1/2) l L c (fun τ => retainedCut (τ/l)) q p ≠ 0 from h)
    have ht' : p.1/q ∈ times := ⟨by linarith [hz.1],by linarith [hz.2]⟩
    have hx := kernel_scaled (shearB e) M q (p.1/q) p.2 X Y
    rw [mul_div_cancel₀ _ hq.ne'] at hx
    rw [hx,norm_mul]
    have hd := exterior_damped (shearB_one_le e) hM' hq (by linarith) hMq hz ht
      (by rw [mul_div_cancel₀ _ hq.ne']; linarith) X Y
    refine (mul_le_mul (hu M hM m hm.bound p) (mul_le_mul
      (kernelFactor_bound (shearB_one_le e) M hq ht') hd (norm_nonneg _) (by positivity))
      (by positivity) hC).trans_eq ?_
    unfold D
    ring
  simp [exteriorKernel,lowWeight,Function.notMem_support.mp h]

#print axioms exterior_major
end Flandrin.OpposingShell
