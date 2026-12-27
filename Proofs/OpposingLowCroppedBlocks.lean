module
public import OpposingLowSquareTruncated

@[expose] public section

/-! The radial large-detuning estimates survive contraction by a
measurable input symbol, separately for every physical scale. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open Flandrin.OpposingCutoff.Small (Four retainedBlock LowMask)
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff

variable {a b c d r K C : ℝ} {A : Params → ℕ → Operator ℝ}

def croppedBlocks (A : Params → ℕ → Operator ℝ) (P : Params → Symbol ℝ)
    (s : Params) (n : ℕ) := (A s n).comp (posOp (P s))

theorem EnergyBlocks.crop (h : EnergyBlocks a b K C A) (P : Params → Symbol ℝ) :
    EnergyBlocks a b K C (croppedBlocks A P) := by
  let U := LinearIsometryEquiv.refl ℂ (Data ℝ)
  have hb (s : Params) (n : ℕ) : ‖croppedBlocks A P s n‖ ≤ ‖A s n‖ :=
    ((A s n).opNorm_comp_le _).trans
      (mul_le_of_le_one_right (norm_nonneg _) ((P s).norm_cutoff U))
  refine ⟨h.positive,h.bound,?_,fun s hs n he => (hb s n).trans (h.middle s hs n he),
    fun s hs n he => (hb s n).trans (h.tail s hs n he)⟩
  intro s hs n
  let Q := energyWindow a b (inputScale s)
  have hc : (posOp (P s)).comp (posOp Q) = (posOp Q).comp (posOp (P s)) :=
    (P s).commute Q U
  unfold croppedBlocks
  rw [ContinuousLinearMap.comp_assoc,hc,← ContinuousLinearMap.comp_assoc,h.input s hs]

def upperSymbol (s : Params) : Symbol ℝ where
  value := (Ici (tinyEnergy s.R s.q)).indicator (fun _ => (1:ℂ))
  measurable := measurable_const.indicator measurableSet_Ici
  bound u := by by_cases h : u ∈ Ici (tinyEnergy s.R s.q) <;> simp [h]

theorem posOp_upperSymbol (M : ℝ) (p : Triple) (f : positiveEnergy) :
    posOp (upperSymbol (dyadicParams M p)) (f:Data ℝ) = (tinyUpper M p.1 f:Data ℝ) := by
  obtain ⟨_,_,_,_,hx,hy⟩ := tiny_sections M p.1 f
  apply Lp.ext
  filter_upwards [pos_ae (upperSymbol (dyadicParams M p)) (f:Data ℝ),hx,hy]
    with u hu h₁ h₂
  rw [hu]
  by_cases h : tinyEnergy M (dyadic p.1) ≤ u
  · rw [h₂ h]
    simp [upperSymbol,dyadicParams,h]
  · rw [h₁ (lt_of_not_ge h)]
    simp [upperSymbol,dyadicParams,h]

theorem radialFiber_upperSymbol (A : Params → ℕ → Operator ℝ) (M : ℝ)
    (J : Finset Triple) (i : ℤ) (n : ℕ) (f : positiveEnergy) :
    radialFiber (croppedBlocks A upperSymbol) M J i n (f:Data ℝ) =
      radialFiber A M J i n (tinyUpper M i f:Data ℝ) := by
  rw [radialFiber,radialFiber,op_sum_apply,op_sum_apply]
  apply Finset.sum_congr rfl
  intro p hp
  rw [croppedBlocks,ContinuousLinearMap.comp_apply,posOp_upperSymbol,(Finset.mem_filter.mp hp).2]

end Flandrin.OpposingTemporal.Stationary.Low
