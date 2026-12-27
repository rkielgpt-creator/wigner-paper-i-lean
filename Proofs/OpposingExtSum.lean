module
public import OpposingExtNorm

@[expose] public section
noncomputable section
namespace Flandrin.OpposingShell
open MeasureTheory Real Set InverseCutoff OpposingGlobal OpposingGlobal.Swap OpposingCutoff.Small
open Wigner.Opposing.Tube OpposingTemporal.Stationary.Low
open scoped ComplexConjugate ComplexInnerProductSpace

/-- The exact selection of dyadic indices may depend on M. Only the
lower bound on Mq and the upper bound on q enter this summation. -/
theorem exterior_sum {e L l c s a R T : ℝ} {j : ℕ} {χ : ℝ → ℝ}
    (he : 0 < e) (hl : l ≤ 1/16) (hc : 0 < c) (hc' : c ≤ 1/24)
    (hj : j ≤ 2) (hχ : Continuous χ)
    (hs : tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e)))
    (hk : ExteriorKernelBounds e L l c s a R T j χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, ∀ hM : 0 < M, 1 ≤ M →
      ∀ I : Finset ℤ, (∀ i ∈ I, 1 ≤ M*dyadic i ∧ dyadic i ≤ 4*l) →
      let ψ := fun τ => retainedCut (τ/l)
      let m := fun i => actualShell e M (1/2) l L c ψ (dyadic i)
      ∑ i ∈ I, ‖exteriorBlocks e hM j χ m s a R T i‖ ≤ C := by
  obtain ⟨D,hD,hk⟩ := hk
  refine ⟨3*D*wideDecayNorm^2*2,by positivity,?_⟩
  intro M hM hM' I hI ψ m
  refine sum_low_dyadic (fun i hi => (hI i hi).1) (by positivity) _ ?_
  intro i hi n hn
  obtain ⟨hMq,hr⟩ := hI i hi
  have hq := dyadic_pos i
  have hq' : 2*dyadic i ≤ 1 := by linarith
  have hψ : Continuous ψ :=
    retained_cut_smooth.continuous.comp (show Continuous (fun τ : ℝ => τ/l) by fun_prop)
  have hm : LowMask (paperB e) (dyadic i) 1 (m i) :=
    actualShell_low hq hq' hc (by linarith) (by linarith) hψ (fun _ => retained_cut_range _)
  obtain ⟨W,hw,hW⟩ := exterior_major (l:=l) (L:=L) hM' hq hq' hMq hc hc' hj hχ hs
  refine (exterior_norm he hM (by linarith : dyadic i ≤ 1) hm hχ j hw hW hD
    (hk M (dyadic i) hM' hq hr hMq)).trans ?_
  rw [div_eq_mul_inv,one_div,inv_pow]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hn) (by positivity)

#print axioms exterior_sum
end Flandrin.OpposingShell
