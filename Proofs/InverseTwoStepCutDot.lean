module
public import InverseFourierCutoffDot
public import InverseShearGeometryDot

@[expose] public section

/-! Paper I supplement §4.1: exact physical regularization of both
step functions, and dominated convergence in actual Weyl operator norm.
The remaining uncut frequency integral is treated separately using the
sharp Gaussian norm. All limits concern actual symbols, not surrogate
masks or an unverified pointwise inverse at the two jump surfaces. -/
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Set Filter Complex Real
open scoped Topology ComplexInnerProductSpace

def cutoffScale (n : ℕ) : ℝ := (n : ℝ)+1

theorem cutoffScale_pos (n : ℕ) : 0 < cutoffScale n := by unfold cutoffScale; positivity

theorem cutoffScale_atTop : Tendsto cutoffScale atTop atTop :=
  tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

def paperCut {d : ℕ} (ε R : ℝ) : Set (PhaseX d) := shearCut (paperB ε) ε R

def paperIndicator {d : ℕ} (ε R : ℝ) : PhaseX d → ℂ :=
  (paperCut (d:=d) ε R).indicator (fun _ => 1)

theorem paperCut_measurable {d : ℕ} (ε R : ℝ) : MeasurableSet (paperCut (d:=d) ε R) := by
  change MeasurableSet ({z : PhaseX d | paperQPlus ε z ≤ R} ∩ {z | paperQMinus ε z ≤ R})
  apply MeasurableSet.inter
  · exact measurableSet_le (paperQPlus_continuous ε).measurable measurable_const
  · exact measurableSet_le (paperQMinus_continuous ε).measurable measurable_const

theorem paperIndicator_integrable {d : ℕ} (ε : ℝ) {R : ℝ} (hR : 0 < R) :
    Integrable (paperIndicator (d:=d) ε R) (phaseVolume d) := by
  haveI : IsFiniteMeasure ((phaseVolume d).restrict (paperCut (d:=d) ε R)) :=
    common_shear_finite ε R hR.le
  exact (integrable_indicator_iff (paperCut_measurable ε R)).mpr (integrable_const (1:ℂ))

def paperCutOperator {d : ℕ} (ε : ℝ) {R : ℝ} (hR : 0 < R) : Operator d :=
  weightedWeyl (paperIndicator (d:=d) ε R) (paperIndicator_integrable ε hR)

theorem paperCutOperator_represents {d : ℕ} (ε : ℝ) {R : ℝ} (hR : 0 < R) :
    representsCut (paperCut (d:=d) ε R) (paperCutOperator ε hR) := by
  haveI : IsFiniteMeasure ((phaseVolume d).restrict (paperCut (d:=d) ε R)) :=
    common_shear_finite ε R hR.le
  obtain ⟨hI,h⟩ := weightedWeyl_indicator (paperCut (d:=d) ε R) (paperCut_measurable ε R)
  exact h

def cutoffMass : ℝ := ∫ v : ℝ, ‖inverseCutoffKernel v‖

theorem cutoffMass_nonneg : 0 ≤ cutoffMass := integral_nonneg fun _ => norm_nonneg _

def regularizedCut {d : ℕ} (ε σ R : ℝ) (n : ℕ) (z : PhaseX d) : ℂ :=
  (Real.exp (σ*(R-shearS (paperB ε) z)) : ℂ) *
    freqCutStep (σ/2) (cutoffScale n) (R-paperQPlus ε z) *
    freqCutStep (σ/2) (cutoffScale n) (R-paperQMinus ε z)

def cutMajor {d : ℕ} (ε σ R : ℝ) (z : PhaseX d) : ℝ :=
  (Real.exp (σ*R)*cutoffMass^2)*Real.exp (-σ*shearS (paperB ε) z)

theorem cutMajor_integrable {d : ℕ} (ε R : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (cutMajor (d:=d) ε σ R) (phaseVolume d) :=
  (shear_gaussian_integrable hσ (paperB_pos ε)).const_mul _

theorem regularizedCut_norm_le {d : ℕ} (ε R : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (n : ℕ) (z : PhaseX d) : ‖regularizedCut ε σ R n z‖ ≤ cutMajor ε σ R z := by
  unfold regularizedCut cutMajor
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hp : ‖freqCutStep (σ/2) (cutoffScale n) (R-paperQPlus ε z)‖ ≤ cutoffMass :=
    freqCutStep_norm_le (by positivity) (cutoffScale_pos n) _
  have hm : ‖freqCutStep (σ/2) (cutoffScale n) (R-paperQMinus ε z)‖ ≤ cutoffMass :=
    freqCutStep_norm_le (by positivity) (cutoffScale_pos n) _
  calc
    _ ≤ Real.exp (σ*(R-shearS (paperB ε) z))*cutoffMass*cutoffMass := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
      · exact hm
      · positivity
      · exact mul_nonneg (Real.exp_pos _).le ((norm_nonneg _).trans hp)
    _ = _ := by
      rw [show σ*(R-shearS (paperB ε) z)=σ*R+(-σ*shearS (paperB ε) z) by ring,Real.exp_add]
      ring

theorem regularizedCut_continuous {d : ℕ} (ε R : ℝ) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    Continuous (regularizedCut (d:=d) ε σ R n) := by
  have hs : Continuous (shearS (d:=d) (paperB ε)) := by unfold shearS; fun_prop
  have hp := (freqCutStep_continuous (show 0 < σ/2 by positivity) (cutoffScale_pos n).ne').comp
    ((continuous_const (y:=R)).sub (paperQPlus_continuous (d:=d) ε))
  have hm := (freqCutStep_continuous (show 0 < σ/2 by positivity) (cutoffScale_pos n).ne').comp
    ((continuous_const (y:=R)).sub (paperQMinus_continuous (d:=d) ε))
  have he : Continuous (fun z : PhaseX d => (Real.exp (σ*(R-shearS (paperB ε) z)) : ℂ)) := by fun_prop
  exact (he.mul hp).mul hm

theorem regularizedCut_integrable {d : ℕ} (ε R : ℝ) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    Integrable (regularizedCut (d:=d) ε σ R n) (phaseVolume d) :=
  (cutMajor_integrable ε R hσ).mono' (regularizedCut_continuous ε R hσ n).aestronglyMeasurable
    (ae_of_all _ fun z => regularizedCut_norm_le ε R hσ n z)

/-- Exactly cancel the two dampings against the external exp(σ(R-S)).
This is a pointwise algebraic identity including the boundary convention. -/
theorem paperTwoStep_identity {d : ℕ} (ε σ R : ℝ) (z : PhaseX d) :
    (Real.exp (σ*(R-shearS (paperB ε) z)) : ℂ) *
      dampedStep (σ/2) (R-paperQPlus ε z) *
      dampedStep (σ/2) (R-paperQMinus ε z) = paperIndicator ε R z := by
  by_cases hp : paperQPlus ε z ≤ R
  · by_cases hm : paperQMinus ε z ≤ R
    · have hz : z ∈ paperCut ε R := ⟨hp,hm⟩
      rw [dampedStep_of_nonneg _ (sub_nonneg.mpr hp), dampedStep_of_nonneg _ (sub_nonneg.mpr hm),
        paperIndicator, indicator_of_mem hz, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      have hq := paperQ_sum ε z
      have hReal : σ*(R-shearS (paperB ε) z) + (-(σ/2))*(R-paperQPlus ε z) +
          (-(σ/2))*(R-paperQMinus ε z) = 0 := by linear_combination (σ/2)*hq
      have hC := congrArg Complex.ofReal hReal
      push_cast at hC ⊢
      rw [hC, Complex.exp_zero]
    · have hz : z ∉ paperCut ε R := fun h => hm h.2
      rw [dampedStep_of_neg _ (sub_neg.mpr (lt_of_not_ge hm)), paperIndicator, indicator_of_notMem hz, mul_zero]
  · have hz : z ∉ paperCut ε R := fun h => hp h.1
    rw [dampedStep_of_neg _ (sub_neg.mpr (lt_of_not_ge hp)), paperIndicator, indicator_of_notMem hz, mul_zero, zero_mul]

theorem regularizedCut_ae_tendsto {d : ℕ} (ε : ℝ) {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R) :
    ∀ᵐ z ∂phaseVolume d, Tendsto (fun n => regularizedCut ε σ R n z) atTop (𝓝 (paperIndicator ε R z)) := by
  filter_upwards [paper_levels_ae_avoid (d:=d) ε hR] with z hz
  have hp := (freqCutStep_tendsto (show 0 < σ/2 by positivity) hz.1).comp cutoffScale_atTop
  have hm := (freqCutStep_tendsto (show 0 < σ/2 by positivity) hz.2).comp cutoffScale_atTop
  have ht := ((tendsto_const_nhds (x := (Real.exp (σ*(R-shearS (paperB ε) z)) : ℂ))).mul hp).mul hm
  rw [paperTwoStep_identity] at ht
  exact ht

def regularizedCutOperator {d : ℕ} (ε R : ℝ) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) : Operator d :=
  weightedWeyl (regularizedCut ε σ R n) (regularizedCut_integrable ε R hσ n)

theorem regularizedCutOperator_tendsto {d : ℕ} (ε : ℝ) {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R) :
    Tendsto (fun n => regularizedCutOperator (d:=d) ε R hσ n) atTop (𝓝 (paperCutOperator ε hR)) := by
  apply weightedWeyl_tendsto (regularizedCut (d:=d) ε σ R) (paperIndicator ε R)
    (regularizedCut_integrable ε R hσ) (paperIndicator_integrable ε hR)
    (cutMajor ε σ R) (cutMajor_integrable ε R hσ)
  · exact fun n => ae_of_all _ fun z => regularizedCut_norm_le ε R hσ n z
  · exact regularizedCut_ae_tendsto ε hσ hR

#print axioms paperCutOperator_represents
#print axioms regularizedCut_integrable
#print axioms paperTwoStep_identity
#print axioms regularizedCut_ae_tendsto
#print axioms regularizedCutOperator_tendsto
end Flandrin.InverseCutoff
