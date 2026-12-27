module
public import OpposingDefectLift

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff Interval
open Real
namespace Defect

variable {a b c d r : ℝ}

/-- The output-window error at the original energy scales.
The exponent three comes from four integrations in z and the exact
square integral of the defect majorant. -/
theorem uniform_whole (hp : Panel a b c d r) (e : ℝ) :
    ∃ ε τ, 0 < ε ∧ 0 < τ ∧
    ∀ (ι : Type) (f : ι → Params) (H : ι → VAmplitude) (j : ℕ) (L : ℝ) (χ : ℝ → ℂ),
      (∀ i, Shell ε L (f i)) → UniformChartMaskDot a b c d H → ContDiff ℝ ∞ χ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, (f i).q ≤ τ*(f i).rho → 2*(f i).eta ≤ τ*(f i).rho →
        ∀ n, WholeBound (lost (shearB e) a b (f i) (radialBand e j χ (H i) n (f i)))
          (C/(f i).M^3) := by
  obtain ⟨δ,μ,hb⟩ := band_exists (shear_pos e)
  let ε := min (δ/2) (1/(8*shearB e))
  have hβ := zero_lt_one.trans_le hb.base
  have he : 0 < ε := lt_min (half_pos hb.radius) (by positivity)
  have hd : 2*ε ≤ δ := by linarith only [show ε ≤ δ/2 from min_le_left _ _]
  have hε : ε ≤ 1/(8*shearB e) := min_le_right _ _
  obtain ⟨τ,hτ,hh⟩ := radial_bound hp hb hd hε
  refine ⟨ε,τ,he,hτ,?_⟩
  intro I f H j L χ hs hH hχ
  obtain ⟨C,hC,h⟩ := hh I L f H j χ hχ hH hs
  refine ⟨C*√(π*(b-a)),by positivity,?_⟩
  intro i hq hη n
  have hm : 0 < (f i).M :=
    mul_pos (mul_pos (zero_lt_one.trans_le (hs i).R) (hs i).q) (sq_pos_of_pos (hs i).rho)
  rw [mul_div_right_comm]
  exact radial_whole hp hb hd hε j n hχ (hH.chartMask i) (hs i) (by positivity) (h i hq hη n)

#print axioms uniform_whole

end Defect
end Flandrin.OpposingTemporal.Stationary.Low
