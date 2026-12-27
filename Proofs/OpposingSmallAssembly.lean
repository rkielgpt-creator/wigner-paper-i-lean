module
public import OpposingSmallPhysicalError

@[expose] public section

/-! Prop. 6.1, §6.9. Sum the absolute localization errors for the
actual weighted physical blocks. The two large-output terms retain
their precise operator order. -/
noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Set InverseCutoff OpposingGlobal OpposingGlobal.Swap
open Wigner.Opposing.Tube OpposingTemporal.Stationary.Low

variable {ε γ₀ s a R δ μ A : ℝ} {j : ℕ} {χ : ℝ → ℝ}

/-- A single bound for the positive low sector, independent of the
dilation, shell set and all measurable temporal masks. -/
theorem physical_small_sum (w : LowWindow (paperB ε) δ μ A a R)
    (hc : SupportChoice A R (shellInner ε a) s γ₀)
    (hg : γ₀ ≤ δ) (hε : 0 < ε) (hj : j ≤ 2) (hχ : Continuous χ)
    (hs : tsupport χ ⊆ Icc (-(1/(16*shearB ε))) (1/(16*shearB ε))) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ M : ℝ, ∀ hM : 0 < M, 1 ≤ M →
      ∀ (Q : ℕ → ℝ) (I : Finset ℕ) (m : ℕ → ℝ × ℝ → ℂ),
      (∀ n ∈ I, 0 < Q n) → (∀ n ∈ I, Q n ≤ δ) →
      (∀ n ∈ I, (2:ℝ)^n ≤ M * Q n) →
      (∀ n ∈ I, LowMask (paperB ε) (Q n) γ₀ (m n)) →
      let H := block 4 ε (one_div_pos.mpr hM) M j χ ∘ m
      let P := annularPosition a R M ∘ Q
      ∑ n ∈ I, ‖(transform 4 ε (P n)).comp (smallOutput (diskPosition s M) H P n)‖ ≤ D := by
  obtain ⟨D,hD,hd⟩ := physical_shell_error w hc hg hε hj hχ hs
  refine ⟨D * 2,by positivity,?_⟩
  intro M hM hM₁ Q I m hq hq' hL hm H P
  refine (Finset.sum_le_sum (fun n hn =>
    hd M hM hM₁ (Q n) (hq n hn) (hq' n hn) n (hL n hn) (m n) (hm n hn))).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (geometric_le I) hD

/-- The sum of the untruncated H blocks needs only the two ordered
estimates for G. Both use the same input mask fixed before the
output radius and detuning restriction. -/
theorem physical_small_reduction (w : LowWindow (paperB ε) δ μ A a R)
    (hc : SupportChoice A R (shellInner ε a) s γ₀)
    (hg : γ₀ ≤ δ) (hε : 0 < ε) (hj : j ≤ 2) (hχ : Continuous χ)
    (hs : tsupport χ ⊆ Icc (-(1/(16*shearB ε))) (1/(16*shearB ε))) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ M : ℝ, ∀ hM : 0 < M, 1 ≤ M →
      ∀ (Q : ℕ → ℝ) (I : Finset ℕ) (m : ℕ → ℝ × ℝ → ℂ),
      (∀ n ∈ I, 0 < Q n) → (∀ n ∈ I, Q n ≤ δ) →
      (∀ n ∈ I, (2:ℝ)^n ≤ M * Q n) →
      (∀ n ∈ I, LowMask (paperB ε) (Q n) γ₀ (m n)) →
      let H := block 4 ε (one_div_pos.mpr hM) M j χ ∘ m
      let P := annularPosition a R M ∘ Q
      let G := remainder (diskPosition s M) H P
      ‖∑ n ∈ I, H n‖ ≤
        ‖∑ n ∈ I, G n‖ + (‖∑ n ∈ I, (transform 4 ε (P n)).comp (G n)‖ + D) := by
  obtain ⟨D,hD,hd⟩ := physical_small_sum w hc hg hε hj hχ hs
  refine ⟨D,hD,?_⟩
  intro M hM hM₁ Q I m hq hq' hL hm H P G
  refine ordered_bound ε I (diskPosition s M) H P ?_ ?_ le_rfl le_rfl
    (hd M hM hM₁ Q I m hq hq' hL hm)
  · exact fun n _ => transform_block 4 ε _ M j χ (m n)
  · exact Cutoff.position_norm _

#print axioms physical_small_sum
#print axioms physical_small_reduction
end Flandrin.OpposingCutoff.Small
