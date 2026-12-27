module
public import OpposingTinyRatioGap

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff Interval
open Real
open Flandrin.OpposingByParts
namespace TinyRatio
attribute [local instance] Measure.Subtype.measureSpace


variable {q η ρ z g U W θ b d Θ : ℝ}

theorem normalized_size (hq : 0 < q) (hq' : q ≤ 1)
    (hη : 0 < η) (he : η ≤ q) (hρ : 0 < ρ) (hr : ρ ≤ q)
    (hz : z ∈ Icc (0:ℝ) 2) (hg : |g| ≤ 2)
    (hu : U ∈ Icc (0:ℝ) d) (hw : W ∈ Icc (0:ℝ) b) (hθ : |θ| ≤ Θ) :
    ‖lowNonresPointDot q η ρ z g U W θ‖ ≤ 2 + d + b + Θ := by
  have he' := (div_le_one hq).mpr he
  have hr' := (div_le_one hq).mpr hr
  have hD : lowNonresScaleDot q η = q := max_eq_left he
  have hb := hw.1.trans hw.2
  have hd := hu.1.trans hu.2
  have ht := (abs_nonneg _).trans hθ
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i <;> simp [lowNonresPointDot,hD,div_self hq.ne',Real.norm_eq_abs,
    abs_of_pos hq,abs_of_pos hη,abs_of_pos hρ,abs_of_nonneg hz.1,abs_of_nonneg hu.1,
    abs_of_nonneg hw.1] <;>
    linarith only [hq',he,hr,he',hr',hz.2,hg,hu.2,hw.2,hθ,hb,hd,ht]

#print axioms normalized_size

end TinyRatio
end Flandrin.OpposingTemporal.Stationary.Low
