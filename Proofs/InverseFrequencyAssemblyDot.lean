module
public import InverseTwoStepCutDot
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-! Paper I supplement §4.1: actual two-frequency compact-cutoff
operator assembly, including the exact normalized-to-angular
Jacobian and Cauchy-denominator algebra. The uncut absolute integral
will require the separate Gaussian norm estimate (4.1). -/
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Set Filter Complex Real Matrix
open scoped Topology ComplexInnerProductSpace ComplexConjugate Matrix

def stepWeight (a R L ξ : ℝ) : ℂ :=
  plusPhase ξ R * inverseCutoff (L⁻¹*ξ) * (stepDenominator a ξ)⁻¹

def normalizedXYWeight (σ R : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℂ :=
  (Real.exp (σ*R) : ℂ) * (stepWeight (σ/2) R (cutoffScale n) p.1 *
    stepWeight (σ/2) R (cutoffScale n) p.2)

def angularChange (ε : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    !![2*Real.pi, 2*Real.pi; 2*Real.pi*ε, -(2*Real.pi*ε)]

theorem angularChange_apply (ε : ℝ) (p : ℝ × ℝ) :
    angularChange ε p = (2*Real.pi*(p.1+p.2),2*Real.pi*ε*(p.1-p.2)) := by
  rw [angularChange,Matrix.toLin_finTwoProd_apply]
  congr 1 <;> ring

theorem angularChange_det (ε : ℝ) :
    LinearMap.det (angularChange ε) = -(8*Real.pi^2*ε) := by
  rw [angularChange,LinearMap.det_toLin,Matrix.det_fin_two]
  simp <;> ring

theorem angularChange_map {ε : ℝ} (hε : 0 < ε) :
    Measure.map (angularChange ε) (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal (8*Real.pi^2*ε)⁻¹ • volume := by
  letI : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hpos : 0 < 8*Real.pi^2*ε := by positivity
  have hdet : LinearMap.det (angularChange ε) ≠ 0 := by rw [angularChange_det]; exact neg_ne_zero.mpr hpos.ne'
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet,angularChange_det,inv_neg,abs_neg,abs_of_pos (inv_pos.mpr hpos)]

/-- Literal linear change of variables from two Mathlib normalized
frequencies to manuscript angular variables (τ,t). Its Jacobian is
8π²ε = (2π)² · 2ε. -/
theorem angularChange_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ε : ℝ} (hε : 0 < ε) (f : ℝ × ℝ → E) (hf : Continuous f) :
    (∫ p : ℝ × ℝ, f (angularChange ε p)) =
      (8*Real.pi^2*ε)⁻¹ • ∫ p : ℝ × ℝ, f p := by
  have hm : Measurable (angularChange ε) := (angularChange ε).continuous_of_finiteDimensional.measurable
  rw [← integral_map_of_stronglyMeasurable hm hf.stronglyMeasurable, angularChange_map hε,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

theorem stepWeight_continuous {a : ℝ} (ha : 0 < a) (R L : ℝ) : Continuous (stepWeight a R L) := by
  have hd : Continuous (fun ξ : ℝ => stepDenominator a ξ) := by unfold stepDenominator; fun_prop
  have hi := hd.inv₀ (stepDenominator_ne ha)
  have h0 : Continuous (fun ξ : ℝ => plusPhase ξ R * inverseCutoff (L⁻¹*ξ)) := by unfold plusPhase; fun_prop
  exact h0.mul hi

theorem normalizedXYWeight_integrable {σ : ℝ} (hσ : 0 < σ) (R : ℝ) (n : ℕ) :
    Integrable (normalizedXYWeight σ R n) (volume : Measure (ℝ × ℝ)) := by
  have h : Integrable (stepWeight (σ/2) R (cutoffScale n)) :=
    freqCutStep_integrable (by positivity) (cutoffScale_pos n).ne' R
  exact (h.mul_prod h).const_mul _

theorem normalizedXYWeight_continuous {σ : ℝ} (hσ : 0 < σ) (R : ℝ) (n : ℕ) :
    Continuous (normalizedXYWeight σ R n) := by
  have hc := stepWeight_continuous (show 0 < σ/2 by positivity) R (cutoffScale n)
  exact continuous_const.mul ((hc.comp continuous_fst).mul (hc.comp continuous_snd))

/-- Exact phase splitting before the frequency change. Every exponential
is the manuscript's physical symbol, with the initial 2π conversion. -/
theorem normalized_phase_identity {d : ℕ} (ε σ R : ℝ) (z : PhaseX d) (p : ℝ × ℝ) :
    (Real.exp (σ*(R-shearS (paperB ε) z)) : ℂ) *
      plusPhase p.1 (R-paperQPlus ε z)*plusPhase p.2 (R-paperQMinus ε z) =
    (Real.exp (σ*R) : ℂ)*plusPhase p.1 R*plusPhase p.2 R*
      dampedShearSymbol (paperB ε) σ (angularChange ε p).1 (angularChange ε p).2 z := by
  rw [angularChange_apply]
  unfold plusPhase dampedShearSymbol paperQPlus paperQMinus
  simp only [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem regularizedCut_frequency {d : ℕ} (ε R : ℝ) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (z : PhaseX d) :
    regularizedCut ε σ R n z =
      ∫ p : ℝ × ℝ, normalizedXYWeight σ R n p *
        dampedShearSymbol (paperB ε) σ (angularChange ε p).1 (angularChange ε p).2 z := by
  unfold regularizedCut freqCutStep
  rw [mul_assoc,← integral_prod_mul, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    unfold normalizedXYWeight stepWeight
    have h := normalized_phase_identity ε σ R z p
    calc
      _ = ((Real.exp (σ*(R-shearS (paperB ε) z)) : ℂ)*
          plusPhase p.1 (R-paperQPlus ε z)*plusPhase p.2 (R-paperQMinus ε z))*
          (inverseCutoff ((cutoffScale n)⁻¹*p.1)*(stepDenominator (σ/2) p.1)⁻¹*
            inverseCutoff ((cutoffScale n)⁻¹*p.2)*(stepDenominator (σ/2) p.2)⁻¹) := by ring
      _ = _ := by rw [h]; ring

def gaussianSymbolCost {d : ℕ} (b σ : ℝ) : ℝ :=
    Real.pi⁻¹^d * ∫ z : PhaseX d, Real.exp (-σ*shearS b z) ∂phaseVolume d

theorem gaussianSymbolCost_nonneg {d : ℕ} (b σ : ℝ) : 0 ≤ gaussianSymbolCost (d:=d) b σ := by
  unfold gaussianSymbolCost
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => (Real.exp_pos _).le)

theorem dampedShearOperator_rough_bound {d : ℕ} {b σ : ℝ} (hb : 0 < b) (hσ : 0 < σ) (τ t : ℝ) :
    ‖dampedShearOperator (d:=d) hb hσ τ t‖ ≤ gaussianSymbolCost (d:=d) b σ := by
  have h := weightedWeyl_bound (dampedShearSymbol (d:=d) b σ τ t)
    (dampedShearSymbol_integrable hb hσ τ t)
  simpa only [dampedShearOperator,symbolCost,dampedShearSymbol_norm,gaussianSymbolCost] using h

def normalizedXYOperator {d : ℕ} (ε R : ℝ) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (p : ℝ × ℝ) : Operator d :=
  normalizedXYWeight σ R n p •
    dampedShearOperator (paperB_pos ε) hσ (angularChange ε p).1 (angularChange ε p).2

theorem normalizedXYOperator_integrable {d : ℕ} (ε R : ℝ) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    Integrable (normalizedXYOperator (d:=d) ε R hσ n) (volume : Measure (ℝ × ℝ)) := by
  have hA := dampedShearOperator_continuous (d:=d) (paperB_pos ε) hσ
  have hC : Continuous (fun p : ℝ × ℝ => normalizedXYWeight σ R n p •
      dampedShearOperator (paperB_pos ε) hσ (angularChange ε p).1 (angularChange ε p).2) :=
    (normalizedXYWeight_continuous hσ R n).smul (hA.comp (angularChange ε).continuous_of_finiteDimensional)
  refine ((normalizedXYWeight_integrable hσ R n).norm.mul_const (gaussianSymbolCost (d:=d) (paperB ε) σ)).mono'
    hC.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  change ‖normalizedXYWeight σ R n p • dampedShearOperator (paperB_pos ε) hσ
    (angularChange ε p).1 (angularChange ε p).2‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (dampedShearOperator_rough_bound (paperB_pos ε) hσ _ _) (norm_nonneg _)

/-- Pair the actual physical operator integral against arbitrary L²
vectors. The compact frequency weights and Gaussian phase majorant
justify Fubini, without assuming an unrestricted L² Wigner L¹ bound. -/
theorem regularizedCutOperator_frequency {d : ℕ} (ε R : ℝ) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    regularizedCutOperator (d:=d) ε R hσ n = ∫ p : ℝ × ℝ, normalizedXYOperator ε R hσ n p := by
  let _ : SFinite (phaseVolume d) := by unfold phaseVolume; infer_instance
  let A := normalizedXYOperator (d:=d) ε R hσ n
  have hA : Integrable A := normalizedXYOperator_integrable ε R hσ n
  apply ContinuousLinearMap.ext
  intro F
  apply ext_inner_left ℂ
  intro G
  let J (p : ℝ × ℝ) (z : PhaseX d) := normalizedXYWeight σ R n p *
    dampedShearSymbol (paperB ε) σ (angularChange ε p).1 (angularChange ε p).2 z * wignerPhase F G z
  let C := Real.pi⁻¹^d*(‖G‖*‖F‖)
  have hC : 0 ≤ C := by unfold C; positivity
  have hcont : Continuous (fun v : (ℝ × ℝ) × PhaseX d => normalizedXYWeight σ R n v.1 *
      dampedShearSymbol (paperB ε) σ (angularChange ε v.1).1 (angularChange ε v.1).2 v.2) := by
    have hw := normalizedXYWeight_continuous hσ R n
    have ht : Continuous (angularChange ε : (ℝ × ℝ) → (ℝ × ℝ)) :=
      (angularChange ε).continuous_of_finiteDimensional
    unfold dampedShearSymbol shearS shearT
    fun_prop
  have hJ : Integrable (Function.uncurry J) ((volume : Measure (ℝ × ℝ)).prod (phaseVolume d)) := by
    refine ((normalizedXYWeight_integrable hσ R n).norm.mul_prod
      ((shear_gaussian_integrable hσ (paperB_pos ε)).mul_const C)).mono'
      ((hcont.measurable.mul ((wignerPhase_meas F G).measurable.comp measurable_snd)).aestronglyMeasurable)
      (ae_of_all _ fun v => ?_)
    change ‖normalizedXYWeight σ R n v.1 * dampedShearSymbol (paperB ε) σ
      (angularChange ε v.1).1 (angularChange ε v.1).2 v.2 * wignerPhase F G v.2‖ ≤ _
    rw [norm_mul, norm_mul, dampedShearSymbol_norm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (wigner_cross_bound F G (qCoord v.2) (pCoord v.2)) (Real.exp_pos _).le) (norm_nonneg _)
  have hEval : Integrable (fun p : ℝ × ℝ => A p F) :=
    (ContinuousLinearMap.apply ℂ (PhysicalH d) F).integrable_comp hA
  calc
    ⟪G, regularizedCutOperator ε R hσ n F⟫ =
      ∫ z, regularizedCut ε σ R n z * wignerPhase F G z ∂phaseVolume d := weightedWeyl_pair _ _ _ _
    _ = ∫ z, ∫ p : ℝ × ℝ, J p z ∂volume ∂phaseVolume d := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => by dsimp only; rw [regularizedCut_frequency ε R hσ n z,← integral_mul_const]
    _ = ∫ p : ℝ × ℝ, ∫ z, J p z ∂phaseVolume d := (integral_integral_swap hJ).symm
    _ = ∫ p : ℝ × ℝ, ⟪G,A p F⟫ := by
      apply integral_congr_ae
      exact ae_of_all _ fun p => by
        change (∫ z, normalizedXYWeight σ R n p * dampedShearSymbol (paperB ε) σ
          (angularChange ε p).1 (angularChange ε p).2 z * wignerPhase F G z ∂phaseVolume d) =
          ⟪G,normalizedXYOperator ε R hσ n p F⟫
        change _ = ⟪G, normalizedXYWeight σ R n p • dampedShearOperator (paperB_pos ε) hσ (angularChange ε p).1 (angularChange ε p).2 F⟫
        simp only [mul_assoc,integral_const_mul,inner_smul_right,dampedShearOperator_pair]
    _ = ⟪G,(∫ p : ℝ × ℝ, A p) F⟫ := by
      rw [ContinuousLinearMap.integral_apply hA F]
      exact (innerSL ℂ G).integral_comp_comm hEval

/-- Algebra of the two Cauchy denominators in the angular variables. -/
theorem normalized_denominator_product (σ ε : ℝ) (p : ℝ × ℝ) :
    ((2*ε : ℝ) : ℂ)^2 * (stepDenominator (σ/2) p.1 * stepDenominator (σ/2) p.2) =
      (ε : ℂ)^2*((σ : ℂ)+((angularChange ε p).1 : ℂ)*I)^2+
        ((angularChange ε p).2 : ℂ)^2 := by
  rw [angularChange_apply]
  unfold stepDenominator
  push_cast
  ring_nf
  simp [I_sq]
  <;> ring

#print axioms angularChange_det
#print axioms angularChange_map
#print axioms angularChange_integral
#print axioms normalized_phase_identity
#print axioms regularizedCut_frequency
#print axioms normalizedXYOperator_integrable
#print axioms regularizedCutOperator_frequency
#print axioms normalized_denominator_product
end Flandrin.InverseCutoff
