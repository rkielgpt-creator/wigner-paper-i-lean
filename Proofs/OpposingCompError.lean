module
public import OpposingCompErrorRow

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {M C b : ℝ} {T : Finset Triple}

def errorCost (C b : ℝ) := C*rootCost*gridCost*b

theorem error_square (hM : 0 < M) (hC : 0 ≤ C) (hs : ∀ p ∈ T, 1 ≤ (dyadicParams M p).M)
    (I : Finset ℤ) {B : ℤ → ℤ → Operator ℝ} (hb : ∀ j, Bessel (B j) b)
    {A : Triple → ℕ → positiveEnergy → positiveEnergy → ℂ}
    (h : ∀ p ∈ T, ∀ (n : ℕ), 1 ≤ n → ∀ (v f : positiveEnergy),
      ‖A p n v f‖ ≤ C * √(gain n (dyadicParams M p).kappa) * damp (dyadicParams M p).M *
        (‖v‖ * ‖B (mIndex p) p.1 (f:Data ℝ)‖)) :
    SquarePair I (orderPair T A) (errorCost C b) := by
  have hr := rootCost_pos
  have hg := gridCost_pos
  have hb' := (hb 0).nonneg
  refine ⟨by unfold errorCost; positivity,?_⟩
  intro ℓ v f
  let J := T.image mIndex
  let n := ℓ+1
  have h₁ : 1 ≤ n := by unfold n; omega
  have h₂ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from h₁)
  let R := √(∑ i ∈ I, ‖v i‖^2)
  let W (i j : ℤ) := ‖v i‖ * ‖B j i (f:Data ℝ)‖
  have hw (i j : ℤ) : 0 ≤ W i j := by unfold W; positivity
  have hi (i : ℤ) :
      ‖orderPair T A i ℓ (v i) f‖ ≤ ∑ j ∈ J, C*rootCost*damp (M*dyadic j)*W i j := by
    refine error_row hM hC h₂ i (W i) (hw i) (fun p => A p n (v i) f) ?_
    intro p hp he
    simpa only [he,W] using h p hp n h₁ (v i) f
  have hd : ∑ j ∈ J, damp (M*dyadic j) ≤ gridCost := by
    apply damp_sum hM
    intro j hj
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
    rw [← m_grid]
    exact hs p hp
  have hn (j : ℤ) : ∑ i ∈ I, W i j ≤ R*(b*‖f‖) :=
    (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
      (mul_le_mul_of_nonneg_left ((hb j).root I (f:Data ℝ)) (sqrt_nonneg _))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hi i).trans ?_)
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ j ∈ J, C*rootCost*damp (M*dyadic j)*(R*(b*‖f‖)) := by
      apply Finset.sum_le_sum
      intro j _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hn j) (by unfold damp; positivity)
    _ ≤ C*rootCost*gridCost*(R*(b*‖f‖)) := by
      rw [← Finset.sum_mul,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity))
        (by unfold R; positivity)
    _ = _ := by unfold R errorCost; ring

theorem geometric_bound {u x y : ℝ} (hu : 0 ≤ u) (hx : u ≤ x) (hy : u ≤ y) :
    u ≤ √x * √y := by
  rw [← Real.sqrt_mul (hu.trans hx)]
  exact (Real.le_sqrt hu (mul_nonneg (hu.trans hx) (hu.trans hy))).mpr
    (by rw [sq]; exact mul_le_mul hx hy hu (hu.trans hx))

theorem interpolate {u v x y : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ C) (hy : 0 ≤ y)
    (h₁ : u ≤ C*x) (h₂ : u ≤ C*y/v) :
    u ≤ (C*√y)*√x*damp v := by
  refine (geometric_bound hu h₁ h₂).trans_eq ?_
  rw [damp,show C*y/v = C*y*(1/v) by ring, Real.sqrt_mul hc,Real.sqrt_mul (mul_nonneg hc hy),
    Real.sqrt_mul hc]
  calc
    _ = (√C)^2*√y*√x*√(1/v) := by ring
    _ = _ := by rw [Real.sq_sqrt hc]

end Flandrin.OpposingTemporal.Stationary.Low.Comparable

