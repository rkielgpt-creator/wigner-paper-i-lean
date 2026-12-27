module
public import OpposingCompRoot
public import OpposingCompRaw

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

def mIndex (p : Triple) := p.1 + 2*p.2.2

theorem m_grid (M : ℝ) (p : Triple) :
    (dyadicParams M p).M = M * dyadic (mIndex p) := by
  simp only [Params.M,Params.lambda,dyadicParams,dyadic,mIndex,
    two_mul,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  ring

theorem input_grid (M : ℝ) (p : Triple) :
    inputScale (dyadicParams M p) = M * dyadic (mIndex p) * 2^p.1 := by
  simp only [inputScale,dyadicParams,dyadic,mIndex,two_mul,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  ring

theorem input_radial (M : ℝ) (p : Triple) :
    inputScale (dyadicParams M p) = M * 4^p.2.2 * 4^p.1 := by
  have h (i : ℤ) : (4:ℝ)^i = (dyadic i)^2 := by
    rw [show (4:ℝ)=2^2 by norm_num,← zpow_natCast,← zpow_mul, mul_comm,zpow_mul,
      zpow_natCast,dyadic]
  rw [h,h]
  simp only [inputScale,dyadicParams]
  ring

variable {M n C : ℝ} {T : Finset Triple}

theorem error_row (hM : 0 < M) (hC : 0 ≤ C) (hn : 0 < n)
    (i : ℤ) (w : ℤ → ℝ) (hw : ∀ j, 0 ≤ w j) (F : Triple → ℂ)
    (hh : ∀ p ∈ T, p.1 = i →
      ‖F p‖ ≤ C * √(gain n (dyadicParams M p).kappa) * damp (dyadicParams M p).M * w (mIndex p)) :
    ‖∑ p ∈ T with p.1 = i, F p‖ ≤
      ∑ j ∈ T.image mIndex, C*rootCost*damp (M*dyadic j)*w j := by
  let J := T.image mIndex
  let K := T.image waveIndex
  let A (r : ℤ × ℤ) := C*√(gain n (M*dyadic r.2))*damp (M*dyadic r.1)*w r.1
  have hi : ∑ p ∈ T with p.1 = i, ‖F p‖ ≤ ∑ r ∈ J ×ˢ K, A r := by
    refine Finset.sum_le_sum_of_injOn (fun p => (mIndex p,waveIndex p)) ?_ ?_ ?_ ?_
    · rintro ⟨i₁,k₁,j₁⟩ h₁ ⟨i₂,k₂,j₂⟩ h₂ he
      have a := (Finset.mem_filter.mp h₁).2
      have b := (Finset.mem_filter.mp h₂).2
      simp only [waveIndex,mIndex,Prod.mk.injEq] at he a b ⊢
      omega
    · intro r hr
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hr
      have ht := (Finset.mem_filter.mp hp).1
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ht,Finset.mem_image_of_mem _ ht⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      simpa only [kappa_grid,m_grid,A] using hh p hp.1 hp.2
    · intro r _ _
      unfold A damp
      have := hw r.1
      positivity
  refine (norm_sum_le _ _).trans (hi.trans ?_)
  rw [Finset.sum_product]
  apply Finset.sum_le_sum
  intro j _
  simp only [A,← Finset.sum_mul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (root_sum hn hM K) hC) (sqrt_nonneg _)) (hw _)

end Flandrin.OpposingTemporal.Stationary.Low.Comparable

