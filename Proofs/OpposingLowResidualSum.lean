module
public import OpposingLowResidualCost

@[expose] public section

/-! A summable part of the actual residual integral for variable
time and energy widths Aᵢ and Wᵢ. The bound covers every finite
family of selected signed detuning and input-energy bands. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.InverseCutoff
open Flandrin.OpposingCutoff.Small (LowMask)
open Flandrin.OpposingShell (Data dyadic dyadic_pos)
open scoped Real Interval ComplexConjugate
variable {a b c d r e M T d₀ C K q A W : ℝ} {H : VAmplitude}
variable {j : ℕ} {χ ψE : ℝ → ℝ}

theorem residual_width_cost (hM : 0 < M) (hq : 0 < q) (hlam : 1 ≤ M*q)
    (hK : 0 ≤ K) (h : M^2*A*W ≤ K*√(M*q)) :
    M*A*W/q ≤ 2*K * detuneWeight (M*q) := by
  calc
    _ = (M^2*A*W)/(M*q) := by field_simp
    _ ≤ (K*√(M*q))/(M*q) := div_le_div_of_nonneg_right h (by positivity)
    _ ≤ _ := by
      rw [detuneWeight,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      have hx := mul_le_mul_of_nonneg_left hlam (show 0 ≤ K*√(M*q) by positivity)
      linarith only [hx]

theorem residual_width_sum (hM : 0 < M) (hC : 0 ≤ C) (hK : 0 ≤ K)
    {I : Finset ℤ} (hI : ∀ i ∈ I, 1 ≤ M*dyadic i) {A W : ℤ → ℝ}
    (h : ∀ i ∈ I, M^2*A i*W i ≤ K*√(M*dyadic i)) :
    ∑ i ∈ I, C * (M*A i*W i/dyadic i) ≤ C*(2*K)*(2*gridCost) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (grid_detuning hM I) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i hi
  rw [mul_assoc C (2*K)]
  exact mul_le_mul_of_nonneg_left
    (residual_width_cost hM (dyadic_pos i) (hI i hi) hK (h i hi)) hC

theorem residual_strip_sum (hp : Panel a b c d r) (hh : ChartMask a b c d H)
    (hE : Continuous ψE) (hT : 0 < T) (hj : j ≤ 2) (hχ : Continuous χ)
    (hs : tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e))) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, 1 ≤ M → ∀ J : Finset Triple,
      (∀ p ∈ J, dyadic p.2.2 ≤ 1) → ∀ (I : Finset ℤ), (∀ i ∈ I, 1 ≤ M*dyadic i) →
      ∀ (A W : ℤ → ℝ), (∀ i ∈ I, 0 ≤ A i ∧ 0 ≤ W i ∧ M^2*A i*W i ≤ K*√(M*dyadic i)) →
      ∃ R : ℤ → ℝ, (∀ i ∈ I, 0 ≤ R i) ∧ (∑ i ∈ I, R i) ≤ C ∧
        ∀ i ∈ I, ∀ m : ℝ × ℝ → ℂ, LowMask (paperB e) (dyadic i) d₀ m →
        ∀ (s : ℝ) (ℓ : ℕ) (v f : Data ℝ),
          ‖stripResidual e M s T j χ m ℓ ψE H J i v f (A i) (W i)‖ ≤ R i * (‖v‖*‖f‖) := by
  obtain ⟨B,hB,hb⟩ := residual_strip_cost (d₀:=d₀) hp hh hE hT hj hχ hs
  have := gridCost_pos
  refine ⟨B*(2*K)*(2*gridCost),by positivity,?_⟩
  intro M hM J hJ I hI A W hw
  have hr := zero_lt_one.trans_le hM
  refine ⟨fun i => B * (M*A i*W i/dyadic i),?_,
    residual_width_sum hr hB hK hI (fun i hi => (hw i hi).2.2),?_⟩
  · intro i hi
    obtain ⟨ha,hW,_⟩ := hw i hi
    have := dyadic_pos i
    positivity
  · intro i hi m hm s ℓ v f
    exact hb M hM J hJ i m hm s _ _ (hw i hi).1 (hw i hi).2.1 ℓ v f

end Flandrin.OpposingTemporal.Stationary.Low
