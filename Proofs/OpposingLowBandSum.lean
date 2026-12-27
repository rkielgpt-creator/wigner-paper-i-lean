module
public import OpposingLowBandIndexSum

@[expose] public section

/-! At fixed 2i+3j the input scale is M4^(i+j) and the output index
is 3(i+j)−(2i+3j). This permits a square sum on the entire strip
(Mq)²ρ³ ≤ 1, including the endpoint where the mass is of order one. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff

variable {M D B C K : ℝ} {J : Finset Triple} {I : Finset ℤ}

theorem band_grouped_sum {P : ℤ → Operator ℝ} (hp : Bessel P B) (hC : 0 ≤ C)
    {W : ℤ → ℝ} (hw : ∀ s, 0 ≤ W s) (hd : ∑ s ∈ J.image bandIndex, W s ≤ D)
    (hi : ∀ p ∈ J, p.1 ∈ I) (hm : ∀ p ∈ J, bandMass (dyadicParams M p) ≤ W (bandIndex p))
    (v : ℤ → positiveEnergy) (f : positiveEnergy) {F : Triple → ℂ}
    (hF : ∀ p ∈ J, ‖F p‖ ≤ C * bandMass (dyadicParams M p) *
      (‖v p.1‖ * ‖P (bandInput p) (f:Data ℝ)‖)) :
    ‖∑ p ∈ J, F p‖ ≤ D*gridCost*C*B*(√(∑ i ∈ I, ‖v i‖^2) * ‖f‖) := by
  have := gridCost_pos
  have hB := hp.nonneg
  refine le_trans (sum_group_bounds J bandIndex F W
    (M:=gridCost*C*B*(√(∑ i ∈ I, ‖v i‖^2) * ‖f‖)) (by positivity) hd ?_) (by apply le_of_eq; ring)
  intro s _
  refine (band_fixed_index (s:=s) (M:=M) hp (hw s) hC (fun p h => (Finset.mem_filter.mp h).2)
    (fun p h => hi p (Finset.mem_filter.mp h).1) ?_ v f
    (fun p h => hF p (Finset.mem_filter.mp h).1)).trans_eq (by ring)
  intro p h
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp h
  rw [← h₂]
  exact hm p h₁

theorem band_weight_sum {P : ℤ → Operator ℝ} (hp : Bessel P B)
    (hM : 0 < M) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hi : ∀ p ∈ J, p.1 ∈ I)
    (hm : ∀ p ∈ J, bandMass (dyadicParams M p) ≤ K * detuneWeight (bandScale (dyadicParams M p)))
    (v : ℤ → positiveEnergy) (f : positiveEnergy) {F : Triple → ℂ}
    (hF : ∀ p ∈ J, ‖F p‖ ≤ C * bandMass (dyadicParams M p) *
      (‖v p.1‖ * ‖P (bandInput p) (f:Data ℝ)‖)) :
    ‖∑ p ∈ J, F p‖ ≤ K*(2*gridCost)*gridCost*C*B*(√(∑ i ∈ I, ‖v i‖^2) * ‖f‖) := by
  refine band_grouped_sum (W:=fun s => K * detuneWeight (M^2*dyadic s)) hp hC
    (fun s => mul_nonneg hK (detuneWeight_nonneg (mul_nonneg (sq_nonneg _) (dyadic_pos _).le)))
    ?_ hi ?_ v f hF
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (grid_detuning (pow_pos hM 2) _) hK
  · intro p h
    rw [← band_scale_grid]
    exact hm p h

end Flandrin.OpposingTemporal.Stationary.Low
