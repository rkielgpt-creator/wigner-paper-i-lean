module
public import WignerSteinStreetActualTestDerivativeDot

@[expose] public section

/-! Singular-safe parameter smoothing of the actual translated
group-word pushforward. Derived from ordinary Euclidean compact
integration by parts and the actual matrix tangent, no asserted
distributional inverse chart, absolute continuity, or Haar density.
The only remaining quantitative inputs are the actual determinant
sublevel and the integrated derivatives of the explicitly given
regularized weighted columns. -/
noncomputable section
namespace WignerPaperISteinStreet
open Matrix NormedSpace Complex MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator BigOperators ContDiff

section Smoothing
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume:Measure E)]

def regThetaWeightDot (ε:ℝ) (W:E→M5) (a:E→ℂ) (p:E) :=
  (safeThetaDot ε (W p).det:ℂ)*a p

def regColumnWeightDot (ε:ℝ) (W:E→M5) (u:V5) (a:E→ℂ) (j:Fin 5) (p:E) :=
  a p*(safeAdjugateVecDot ε (W p) u j:ℂ)

def regBadWeightDot (ε:ℝ) (W:E→M5) (a:E→ℂ) (p:E) :=
  ‖a p‖*(1-safeThetaDot ε (W p).det)

def regBadSetDot (ε:ℝ) (W:E→M5) : Set E :=
  {p: E | |(W p).det| ≤ Real.sqrt ε}

theorem regThetaWeight_contDiff_dot {ε:ℝ} (hε:0<ε) {W:E→M5} {a:E→ℂ}
    (hW:ContDiff ℝ ∞ W) (ha:ContDiff ℝ 1 a) :
    ContDiff ℝ 1 (regThetaWeightDot ε W a) := by
  have hT:ContDiff ℝ 1 (fun p:E=>safeThetaDot ε (W p).det) :=
    (safeTheta_contDiff_dot hε 1).comp
      ((det_smooth_of_matrix hW).of_le (by norm_num))
  exact (Complex.ofRealCLM.contDiff.comp hT).mul ha

theorem safeAdjugateVec_contDiff_dot {ε:ℝ} (hε:0<ε) {W:E→M5} (u:V5)
    (hW:ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (fun p=>safeAdjugateVecDot ε (W p) u) := by
  have hA:ContDiff ℝ ∞ (fun p:E=>(W p).adjugate*ᵥu) :=
    (ContinuousLinearMap.apply ℝ V5 u).contDiff.comp
      ((matrixMulVecCLM.toContinuousLinearMap.contDiff).comp
        (adjugate_smooth_of_matrix hW))
  exact ((safeRecip_contDiff_dot hε ∞).comp (det_smooth_of_matrix hW)).smul hA

theorem regColumnWeight_contDiff_dot {ε:ℝ} (hε:0<ε) {W:E→M5} {a:E→ℂ}
    (u:V5) (j:Fin 5) (hW:ContDiff ℝ ∞ W) (ha:ContDiff ℝ 1 a) :
    ContDiff ℝ 1 (regColumnWeightDot ε W u a j) := by
  have hC:ContDiff ℝ 1 (fun p:E=>safeAdjugateVecDot ε (W p) u j) :=
    ((ContinuousLinearMap.proj (R:=ℝ) j).contDiff).comp
      ((safeAdjugateVec_contDiff_dot hε u hW).of_le (by norm_num))
  exact ha.mul (Complex.ofRealCLM.contDiff.comp hC)

/-- The bad weight estimates the discarded part on the whole
parameter domain, using the true determinant threshold. -/
theorem regBadWeight_integrable_dot {ε:ℝ} (hε:0<ε) {W:E→M5} {a:E→ℂ}
    (hW:ContDiff ℝ ∞ W) (ha:Continuous a) (hsa:HasCompactSupport a) :
    Integrable (regBadWeightDot ε W a) volume := by
  have hT:Continuous (fun p:E=>safeThetaDot ε (W p).det) :=
    (safeTheta_contDiff_dot hε 1).continuous.comp (det_smooth_of_matrix hW).continuous
  exact (ha.norm.mul (continuous_const.sub hT)).integrable_of_hasCompactSupport
    hsa.norm.mul_right

theorem regBadSet_measurable_dot {ε:ℝ} {W:E→M5} (hW:ContDiff ℝ ∞ W) :
    MeasurableSet (regBadSetDot ε W) :=
  (isClosed_le (det_smooth_of_matrix hW).continuous.abs continuous_const).measurableSet

theorem regBadWeight_bound_dot {ε:ℝ} (hε:0<ε) {W:E→M5} {a:E→ℂ}
    (hW:ContDiff ℝ ∞ W) (ha:Continuous a) (hsa:HasCompactSupport a) :
    (∫ p,regBadWeightDot ε W a p) ≤
      (∫ p in regBadSetDot ε W,‖a p‖)+ε*(∫ p,‖a p‖) := by
  have hI:Integrable (fun p=>‖a p‖) volume:=
    ha.norm.integrable_of_hasCompactSupport hsa.norm
  have hS:=regBadSet_measurable_dot (ε:=ε) hW
  have hJ:=hI.indicator hS
  rw [←integral_indicator hS,←integral_const_mul,←integral_add hJ (hI.const_mul ε)]
  apply integral_mono (regBadWeight_integrable_dot hε hW ha hsa)
    (hJ.add (hI.const_mul ε))
  intro p
  rw [Pi.add_apply]
  by_cases hp:p∈regBadSetDot ε W
  · rw [Set.indicator_of_mem hp]
    have ht:1-safeThetaDot ε (W p).det≤1:=by
      linarith [(safeTheta_bounds_dot hε (W p).det).1]
    exact (mul_le_of_le_one_right (norm_nonneg _) ht).trans
      (le_add_of_nonneg_right (mul_nonneg hε.le (norm_nonneg _)))
  · rw [Set.indicator_of_notMem hp,zero_add]
    have hd:Real.sqrt ε≤|(W p).det|:=by
      exact le_of_lt (lt_of_not_ge hp)
    calc
      _ ≤ ‖a p‖*ε:=mul_le_mul_of_nonneg_left
        (safeTheta_residual_small_dot hε hd) (norm_nonneg _)
      _ = _:=mul_comm _ _

/-- Error from replacing an arbitrary compact parameter amplitude
by the determinant-regularized good part, for any genuine bounded
continuous test. -/
theorem regGoodReplacement_bound_dot {ε:ℝ} (hε:0<ε)
    {W:E→M5} {a g:E→ℂ} (hW:ContDiff ℝ ∞ W) (ha:ContDiff ℝ 1 a)
    (hsa:HasCompactSupport a) (hg:Continuous g) {M:ℝ}
    (hM:0≤M) (hgB:∀ p,‖g p‖≤M) :
    ‖(∫ p,a p*g p)-(∫ p,regThetaWeightDot ε W a p*g p)‖ ≤
      M*(∫ p,regBadWeightDot ε W a p) := by
  have hsaG:HasCompactSupport (regThetaWeightDot ε W a):=hsa.mul_left
  have hG:Continuous (regThetaWeightDot ε W a):=(regThetaWeight_contDiff_dot hε hW ha).continuous
  have hI:Integrable (fun p=>a p*g p) volume:=
    (ha.continuous.mul hg).integrable_of_hasCompactSupport hsa.mul_right
  have hJ:Integrable (fun p=>regThetaWeightDot ε W a p*g p) volume:=
    (hG.mul hg).integrable_of_hasCompactSupport hsaG.mul_right
  rw [←integral_sub hI hJ]
  calc
    _ ≤ ∫ p,‖a p*g p-regThetaWeightDot ε W a p*g p‖:=norm_integral_le_integral_norm _
    _ ≤ ∫ p,M*regBadWeightDot ε W a p:=by
      apply integral_mono (hI.sub hJ).norm
        ((regBadWeight_integrable_dot hε hW ha.continuous hsa).const_mul M)
      intro p
      have ht:0≤1-safeThetaDot ε (W p).det:=
        sub_nonneg.mpr (safeTheta_bounds_dot hε (W p).det).2
      have hEq:a p*g p-regThetaWeightDot ε W a p*g p=
          ((1-safeThetaDot ε (W p).det:ℝ):ℂ)*(a p*g p) := by
        push_cast
        unfold regThetaWeightDot
        ring
      simp only [Pi.sub_apply]
      rw [hEq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,norm_mul]
      unfold regBadWeightDot
      calc
        _ ≤ (1-safeThetaDot ε (W p).det)*(‖a p‖*M):=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hgB p) (norm_nonneg _)) ht
        _ = _:=by ring
    _ = _:=integral_const_mul M _

end Smoothing

#print axioms regThetaWeight_contDiff_dot
#print axioms safeAdjugateVec_contDiff_dot
#print axioms regColumnWeight_contDiff_dot
#print axioms regBadWeight_bound_dot
#print axioms regGoodReplacement_bound_dot
end WignerPaperISteinStreet
