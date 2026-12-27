module
public import OpposingLowSquarePair

@[expose] public section

/-! Transfer an error measured by its square sum across q to the
original physical synthesis after subtraction of selected bands. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open Flandrin.OpposingCutoff.Small (Four retainedBlock LowMask)
open scoped InnerProductSpace Topology Real

variable {e M s T d K C D P : ℝ} {j : ℕ} {χ : ℝ → ℝ} {m : ℤ → ℝ × ℝ → ℂ}
variable {I : Finset ℤ} {J : Finset Triple} {A : Params → ℕ → Operator ℝ}
variable {H : Params → Operator Four} {B : ℤ → Operator Four} {Q : ℤ → Symbol Four}

theorem square_error_synthesis
    (he : 0 < e) (hM : 0 < M) (hK : 0 < K) (hχ : Continuous χ) (hd : d ≤ 1)
    (hq : ∀ i ∈ I, dyadic i ≤ d) (hm : ∀ i ∈ I, LowMask (paperB e) (dyadic i) d (m i))
    (hJ : ∀ p ∈ J, p.1 ∈ I)
    (hH : ∀ p ∈ J, CartesianBlock (A (dyadicParams M p)) (H (dyadicParams M p)))
    {F : ℤ → ℕ → positiveEnergy → positiveEnergy → ℂ}
    (herr : SquarePair I F D)
    (hF : ∀ i ∈ I, ∀ (ℓ : ℕ) (v f : positiveEnergy),
      retainedLowPair e M (dyadic i) s T K j χ (m i) ℓ (v:Data ℝ) (f:Data ℝ) -
      ⟪(v:Data ℝ),radialFiber A M J i (ℓ+1) (f:Data ℝ)⟫_ℂ = F i ℓ v f)
    (hB : Left B Q) (hQ : Overlap Q P) (hc : ‖∑ p ∈ J, cartesianTerm H B Q M p‖ ≤ C) :
    ‖∑ i ∈ I, (synthesisOp B Q i).comp
      (physicalCoordinates (retainedBlocks e hM j χ m s T i))‖ ≤ C + P*D := by
  let G i := physicalCoordinates (retainedBlocks e hM j χ m s T i)
  let Y := cartesianAt H M J
  have hz (i) (hi : i ∈ I) (v f : Data Four) :
      HasSum (fun n : HarmonicLabel => F i n.1
        (modeCoeff harmonicCopy v n) (modeCoeff harmonicCopy f n)) ⟪v,(G i-Y i) f⟫_ℂ := by
    change HasSum _ ⟪v,G i f-Y i f⟫_ℂ
    rw [inner_sub_right]
    simp only [← hF i hi]
    exact (physical_low_pair (hm i hi) he hM (dyadic_pos i) ((hq i hi).trans hd) hd
      hK hχ s T j v f).sub ((cartesianAt_block hH i).pair v f)
  have hw := herr.synthesis (R:=fun i => G i - Y i) hz hB hQ
  simp only [ContinuousLinearMap.comp_sub,Finset.sum_sub_distrib,Y,cartesianAt_fibers hJ] at hw
  rw [norm_sub_rev] at hw
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add hc hw)

end Flandrin.OpposingTemporal.Stationary.Low
