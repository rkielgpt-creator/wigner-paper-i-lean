module
public import OpposingLowBandSum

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

variable {a b c d r M C K : ℝ} {J : Finset Triple} {I : Finset ℤ} {w : ℕ}

theorem band_scalar_square {G : Params → ℕ → ℝ → ℝ → ℂ}
    (hM : 0 < M) (hK : 0 ≤ K) (hC : 0 ≤ C) (ha : 0 < a) (hw : b ≤ a*4^w)
    (hi : ∀ p ∈ J, p.1 ∈ I)
    (hm : ∀ p ∈ J, bandMass (dyadicParams M p) ≤ K * detuneWeight (bandScale (dyadicParams M p)))
    (hF : ∀ p ∈ J, ∀ (ℓ : ℕ) (v f : positiveEnergy),
      ‖scalarBandPair G (dyadicParams M p) ℓ v f‖ ≤
        C * bandMass (dyadicParams M p) *
          (‖v‖ * ‖posOp (energyWindow a b (inputScale (dyadicParams M p))) (f:Data ℝ)‖)) :
    SquarePair I (fun i ℓ v f => scalarFiberPair G M J i (ℓ+1) v (tinyUpper M i f))
      (K*(2*gridCost)*gridCost*C*overlapFactor w) := by
  let P := fun k : ℤ => posOp (energyWindow a b (M*4^k))
  have hp : Bessel P (overlapFactor w) :=
    (energyWindow_overlap ha hM (by norm_num : (1:ℝ) < 4) hw).analysis
      (LinearIsometryEquiv.refl ℂ (Data ℝ))
  have := gridCost_pos
  have hn := hp.nonneg
  refine ⟨by positivity,?_⟩
  intro ℓ v f
  let F := fun p : Triple => scalarBandPair G (dyadicParams M p) ℓ (v p.1) (tinyUpper M p.1 f)
  have he : ∑ i ∈ I, scalarFiberPair G M J i (ℓ+1) (v i) (tinyUpper M i f) =
      ∑ p ∈ J, F p := by
    rw [← Finset.sum_fiberwise_of_maps_to hi]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro p hp'
    rw [← (Finset.mem_filter.mp hp').2]
    rfl
  rw [he]
  refine band_weight_sum hp hM hK hC hi hm v f ?_
  intro p h
  have hη := dyadic_pos p.2.1
  have hm' : 0 ≤ C * bandMass (dyadicParams M p) := by
    simp only [bandMass,dyadicParams]
    positivity
  refine (hF p h ℓ (v p.1) (tinyUpper M p.1 f)).trans ?_
  rw [band_input_grid]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (tinyUpper_posOp M p.1 f _) (norm_nonneg _)) hm'

end Flandrin.OpposingTemporal.Stationary.Low
