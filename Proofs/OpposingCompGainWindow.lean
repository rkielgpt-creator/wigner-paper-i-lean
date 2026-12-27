module
public import OpposingCompGainSlices

@[expose] public section

/-! The shell index can be chosen separately in each part of the
low sum. The harmonic gain is summed over κ after this index. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace
variable {a b c d C M e a₁ c₁ L c₀ : ℝ} {j ℓ : ℕ}
variable {G : Params → ℕ → ℝ → ℝ → ℂ} {p : Params} {H : VAmplitude} {χ ψ ψE : ℝ → ℝ}

theorem whole_scalar (h : WholeBound (G p (ℓ+1)) C) (v f : positiveEnergy) :
    ‖scalarBandPair G p ℓ v f‖ ≤ C * (‖v‖ * ‖f‖) := by
  obtain ⟨hf,hle⟩ := h (f:Data ℝ) (Lp.memLp _)
  let y := hf.toLp _
  have he : scalarBandPair G p ℓ v f = ⟪(v:Data ℝ),y⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with u hu
    unfold y
    rw [RCLike.inner_apply',hu]
  rw [he]
  rw [ltwo_toLp hf,ltwo_toLp (Lp.memLp (f:Data ℝ)),Lp.toLp_coeFn] at hle
  refine (norm_inner_le_norm _ _).trans ?_
  calc
    _ ≤ ‖v‖*(C*‖f‖) := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    _ = _ := by ring

theorem actual_whole_window (hh : ChartMask a b c d (actualChart H)) (hM : 0 < M)
    (p : Triple) (hC : 0 ≤ C)
    (h : WholeBound (actualBand e a₁ c₁ L c₀ j χ ψ ψE H (dyadicParams M p) (ℓ+1)) C)
    (v f : positiveEnergy) :
    ‖scalarBandPair (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) (dyadicParams M p) ℓ
      v (tinyUpper M p.1 f)‖ ≤ C * (‖v‖ *
        ‖posOp (energyWindow a b (inputScale (dyadicParams M p))) (f:Data ℝ)‖) := by
  have hs : 0 < inputScale (dyadicParams M p) :=
    mul_pos (mul_pos hM (pow_pos (dyadic_pos _) _)) (pow_pos (dyadic_pos _) _)
  rw [scalarBandPair_window hh (dyadic_pos _) hs]
  refine (whole_scalar (G:=actualBand e a₁ c₁ L c₀ j χ ψ ψE H) (p:=dyadicParams M p)
    h v _).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (((energyCut.le_of_opNorm_le energyCut_norm _).trans_eq (one_mul _)).trans
      (tinyUpper_posOp M p.1 f _)) (norm_nonneg _)) hC

end Flandrin.OpposingTemporal.Stationary.Low.Comparable
