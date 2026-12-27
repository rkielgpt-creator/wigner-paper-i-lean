module
public import OpposingLowScalarError

@[expose] public section

/-! From a radial comparison at each q to synthesis on the original
compact large-output window, after insertion of the physical Q. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open Flandrin.OpposingCutoff.Small (Four retainedBlock LowMask)
open scoped InnerProductSpace Topology Real

variable {e M s T d K C : ℝ} {j : ℕ} {χ : ℝ → ℝ} {m : ℤ → ℝ × ℝ → ℂ}
variable {I : Finset ℤ} {J : Finset Triple} {A : Params → ℕ → Operator ℝ}
variable {H : Params → Operator Four} {B : ℤ → Operator Four} {Q : ℤ → Symbol Four}

def radialFiber (A : Params → ℕ → Operator ℝ) (M : ℝ) (J : Finset Triple) (i : ℤ) (n : ℕ) :=
  ∑ p ∈ J with p.1 = i, A (dyadicParams M p) n

def cartesianAt (H : Params → Operator Four) (M : ℝ) (J : Finset Triple) (i : ℤ) :=
  ∑ p ∈ J with p.1 = i, H (dyadicParams M p)

theorem cartesianAt_block
    (h : ∀ p ∈ J, CartesianBlock (A (dyadicParams M p)) (H (dyadicParams M p))) (i : ℤ) :
    CartesianBlock (radialFiber A M J i) (cartesianAt H M J i) := by
  exact CartesianBlock.sum _ (P:=fun p => A (dyadicParams M p)) (T:=fun p => H (dyadicParams M p))
    (fun p hp => h p (Finset.mem_filter.mp hp).1)

theorem cartesianAt_fibers (h : ∀ p ∈ J, p.1 ∈ I) (H : Params → Operator Four)
    (M : ℝ) (B : ℤ → Operator Four) (Q : ℤ → Symbol Four) :
    ∑ i ∈ I, (synthesisOp B Q i).comp (cartesianAt H M J i) =
      ∑ p ∈ J, cartesianTerm H B Q M p := by
  rw [← Finset.sum_fiberwise_of_maps_to h]
  apply Finset.sum_congr rfl
  intro i _
  ext x : 1
  rw [ContinuousLinearMap.comp_apply,cartesianAt,op_sum_apply,map_sum,op_sum_apply]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← (Finset.mem_filter.mp hp).2]
  rfl

theorem scalar_error_synthesis
    (he : 0 < e) (hM : 0 < M) (hK : 0 < K) (hχ : Continuous χ) (hd : d ≤ 1)
    (hq : ∀ i ∈ I, dyadic i ≤ d) (hm : ∀ i ∈ I, LowMask (paperB e) (dyadic i) d (m i))
    (hJ : ∀ p ∈ J, p.1 ∈ I)
    (hH : ∀ p ∈ J, CartesianBlock (A (dyadicParams M p)) (H (dyadicParams M p)))
    {D : ℤ → ℝ}
    (herr : ∀ i ∈ I, ScalarError e M (dyadic i) s T K j χ (m i) (radialFiber A M J i) (D i))
    (hB : Left B Q) (hc : ‖∑ p ∈ J, cartesianTerm H B Q M p‖ ≤ C) :
    ‖∑ i ∈ I, (synthesisOp B Q i).comp
      (physicalCoordinates (retainedBlocks e hM j χ m s T i))‖ ≤ C + ∑ i ∈ I, D i := by
  let G i := physicalCoordinates (retainedBlocks e hM j χ m s T i)
  have hg : ∑ i ∈ I, ‖G i - cartesianAt H M J i‖ ≤ ∑ i ∈ I, D i := by
    apply Finset.sum_le_sum
    intro i hi
    exact (herr i hi).opNorm (cartesianAt_block hH i) (hm i hi) he hM (dyadic_pos i)
      ((hq i hi).trans hd) hd hK hχ
  have hb (i : ℤ) (_ : i ∈ I) : ‖synthesisOp B Q i‖ ≤ 1 :=
    ((B i).opNorm_comp_le (freqOp (Q i))).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hB.bound i)).trans ((Q i).norm_cutoff (pl Four)))
  have hw := left_error I hb hg
  rw [cartesianAt_fibers hJ,norm_sub_rev] at hw
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add hc hw)

end Flandrin.OpposingTemporal.Stationary.Low
