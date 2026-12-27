module
public import InverseFrequencyAssemblyDot
public import ShearVacuumNorm
public import ShearKernelTail
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic

@[expose] public section

/-! Actual operator-norm absolute convergence of the manuscript's
damped two-frequency inverse formula (4.3). Every frequency weight,
cutoff, physical Weyl operator, and change of variables is explicit.
We use the exact physical Gaussian norm and the integrable scalar
majorant for each fixed positive damping parameter. -/
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Complex Filter Set
open scoped Topology ComplexInnerProductSpace BigOperators

def uncutStepWeight (a R ξ : ℝ) : ℂ :=
  plusPhase ξ R*(stepDenominator a ξ)⁻¹

def uncutXYWeight (σ R : ℝ) (p : ℝ × ℝ) : ℂ :=
  (Real.exp (σ*R) : ℂ)*(uncutStepWeight (σ/2) R p.1*uncutStepWeight (σ/2) R p.2)

def uncutXYOperator {d : ℕ} (ε R : ℝ) {σ : ℝ} (hσ : 0 < σ) (p : ℝ × ℝ) : Operator d :=
  uncutXYWeight σ R p •
    dampedShearOperator (paperB_pos ε) hσ (angularChange ε p).1 (angularChange ε p).2

theorem uncutStepWeight_continuous {a : ℝ} (ha : 0 < a) (R : ℝ) :
    Continuous (uncutStepWeight a R) := by
  have hc : Continuous (fun ξ : ℝ => stepDenominator a ξ) := by unfold stepDenominator; fun_prop
  have hp : Continuous (fun ξ : ℝ => plusPhase ξ R) := by unfold plusPhase; fun_prop
  exact hp.mul (hc.inv₀ (stepDenominator_ne ha))

theorem uncutXYWeight_continuous {σ : ℝ} (hσ : 0 < σ) (R : ℝ) :
    Continuous (uncutXYWeight σ R) := by
  have hp := uncutStepWeight_continuous (show 0 < σ/2 by positivity) R
  exact continuous_const.mul ((hp.comp continuous_fst).mul (hp.comp continuous_snd))

theorem uncutXYOperator_continuous {d : ℕ} (ε R : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Continuous (uncutXYOperator (d:=d) ε R hσ) :=
  (uncutXYWeight_continuous hσ R).smul
    ((dampedShearOperator_continuous (d:=d) (paperB_pos ε) hσ).comp
      (angularChange ε).continuous_of_finiteDimensional)

theorem dampedShear_exact {d : ℕ} {b σ : ℝ} (hb : 0 < b) (hσ : 0 < σ) (τ t : ℝ) :
    dampedShearOperator (d:=d) hb hσ τ t =
      ShearVacuum.weyl d hb (show 0 < (Shear.dampFreq σ τ).re by simpa using hσ) t := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  rw [dampedShearOperator_pair,ShearVacuum.pairing]
  rfl

theorem uncutStepWeight_norm (a R ξ : ℝ) :
    ‖uncutStepWeight a R ξ‖ = ‖Shear.dampFreq a (2*Real.pi*ξ)‖⁻¹ := by
  unfold uncutStepWeight
  rw [norm_mul,show ‖plusPhase ξ R‖=1 by simp [plusPhase,Complex.norm_exp,Complex.mul_re],
    one_mul,norm_inv]
  rfl

theorem uncutXYOperator_integrable {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (R : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (uncutXYOperator (d:=d) ε R hσ) (volume : Measure (ℝ × ℝ)) := by
  let _ : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hJ := (Shear.cauchy_inverse_integrable (d:=d) hd (paperB_pos ε) hσ hε).comp_smul
    (by positivity : (2*Real.pi : ℝ) ≠ 0)
  apply (hJ.const_mul (Real.exp (σ*R))).mono'
    (uncutXYOperator_continuous (d:=d) ε R hσ).aestronglyMeasurable
  filter_upwards with p
  simp only [uncutXYOperator,uncutXYWeight,norm_smul,norm_mul,uncutStepWeight_norm,
    norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),angularChange_apply,
    dampedShear_exact,ShearVacuum.weyl_norm,Shear.dampFreq_re,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,mul_inv, mul_add (2*Real.pi) p.1 p.2,
    show 2*Real.pi*ε*(p.1-p.2) = ε*(2*Real.pi*p.1-2*Real.pi*p.2) by ring]
  exact le_of_eq (by ring)

def cutFactor (n : ℕ) (p : ℝ × ℝ) : ℂ :=
  inverseCutoff ((cutoffScale n)⁻¹*p.1)*inverseCutoff ((cutoffScale n)⁻¹*p.2)

theorem cutFactor_norm_le (n : ℕ) (p : ℝ × ℝ) : ‖cutFactor n p‖ ≤ 1 := by
  unfold cutFactor
  rw [norm_mul]
  simpa only [one_mul] using mul_le_mul (inverseCutoff_norm_le _) (inverseCutoff_norm_le _)
    (norm_nonneg _) zero_le_one

theorem cutFactor_tendsto (p : ℝ × ℝ) :
    Tendsto (fun n => cutFactor n p) atTop (𝓝 1) := by
  simpa only [cutFactor,Function.comp_apply,one_mul] using ((inverseCutoff_scaled_tendsto p.1).comp cutoffScale_atTop).mul
    ((inverseCutoff_scaled_tendsto p.2).comp cutoffScale_atTop)

theorem normalizedXYOperator_eq_cutFactor {d : ℕ} (ε R : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (n : ℕ) (p : ℝ × ℝ) :
    normalizedXYOperator (d:=d) ε R hσ n p = cutFactor n p • uncutXYOperator ε R hσ p := by
  unfold normalizedXYOperator uncutXYOperator
  rw [smul_smul]
  congr 1
  unfold normalizedXYWeight stepWeight uncutXYWeight uncutStepWeight cutFactor
  ring

theorem normalizedUncut_tendsto {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (R : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun n => ∫ p : ℝ × ℝ, normalizedXYOperator (d:=d) ε R hσ n p) atTop
      (𝓝 (∫ p : ℝ × ℝ, uncutXYOperator (d:=d) ε R hσ p)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p => ‖uncutXYOperator (d:=d) ε R hσ p‖)
  · exact Eventually.of_forall fun n => (normalizedXYOperator_integrable (d:=d) ε R hσ n).aestronglyMeasurable
  · exact Eventually.of_forall fun n => ae_of_all _ fun p => by
      rw [normalizedXYOperator_eq_cutFactor,norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutFactor_norm_le n p)
  · exact (uncutXYOperator_integrable hd hε R hσ).norm
  · exact ae_of_all _ fun p => by
      simp_rw [normalizedXYOperator_eq_cutFactor]
      simpa only [one_smul] using (cutFactor_tendsto p).smul
        (tendsto_const_nhds (x:=uncutXYOperator (d:=d) ε R hσ p))

theorem cutOperator_eq_uncutXY {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) {σ R : ℝ}
    (hσ : 0 < σ) (hR : 0 < R) :
    paperCutOperator (d:=d) ε hR = ∫ p : ℝ × ℝ, uncutXYOperator (d:=d) ε R hσ p := by
  have h₁ := regularizedCutOperator_tendsto (d:=d) ε hσ hR
  have h₂ := normalizedUncut_tendsto hd hε R hσ
  simp_rw [regularizedCutOperator_frequency] at h₁
  exact tendsto_nhds_unique h₁ h₂

def shearZ (σ τ : ℝ) : ℂ := (σ : ℂ)+(τ : ℂ)*I

def angularDenominator (ε σ τ t : ℝ) : ℂ :=
  (ε:ℂ)^2*(shearZ σ τ)^2+(t:ℂ)^2

theorem angularDenominator_ne {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (τ t : ℝ) :
    angularDenominator ε σ τ t ≠ 0 := by
  intro h
  have hI := congrArg Complex.im h
  have hR := congrArg Complex.re h
  have hI' : (angularDenominator ε σ τ t).im = 2*ε^2*σ*τ := by
    unfold angularDenominator shearZ
    simp [pow_two,Complex.mul_re,Complex.mul_im] <;> ring
  rw [hI',Complex.zero_im] at hI
  have hτ : τ=0 := by
    exact (mul_eq_zero.mp hI).resolve_left (by positivity)
  have hR' : (angularDenominator ε σ 0 t).re = ε^2*σ^2+t^2 := by
    unfold angularDenominator shearZ
    simp [pow_two,Complex.mul_re,Complex.mul_im] <;> ring
  rw [hτ,hR',Complex.zero_re] at hR
  have : 0 < ε^2*σ^2+t^2 := by positivity
  linarith

def angularUncutWeight (ε σ R : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (shearZ σ p.1*(R:ℂ))/angularDenominator ε σ p.1 p.2

def angularUncutOperator {d : ℕ} (ε R : ℝ) {σ : ℝ} (hσ : 0 < σ) (p : ℝ × ℝ) : Operator d :=
  angularUncutWeight ε σ R p • dampedShearOperator (paperB_pos ε) hσ p.1 p.2

theorem angularUncutOperator_continuous {d : ℕ} {ε : ℝ} (hε : 0 < ε) (R : ℝ) {σ : ℝ}
    (hσ : 0 < σ) : Continuous (angularUncutOperator (d:=d) ε R hσ) := by
  have hA := dampedShearOperator_continuous (d:=d) (paperB_pos ε) hσ
  have hD : Continuous (fun p : ℝ × ℝ => angularDenominator ε σ p.1 p.2) := by
    unfold angularDenominator shearZ; fun_prop
  have hN : Continuous (fun p : ℝ × ℝ => Complex.exp (shearZ σ p.1*(R:ℂ))) := by unfold shearZ; fun_prop
  exact (hN.div hD (fun p => angularDenominator_ne hε hσ p.1 p.2)).smul hA

theorem uncutXYWeight_eq_angular {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (R : ℝ)
    (p : ℝ × ℝ) :
    uncutXYWeight σ R p = ((4*ε^2:ℝ):ℂ)*angularUncutWeight ε σ R (angularChange ε p) := by
  have hD := normalized_denominator_product σ ε p
  change ((2*ε:ℝ):ℂ)^2*(stepDenominator (σ/2) p.1*stepDenominator (σ/2) p.2) =
    angularDenominator ε σ (angularChange ε p).1 (angularChange ε p).2 at hD
  have hE : ((Real.exp (σ*R):ℝ):ℂ)*plusPhase p.1 R*plusPhase p.2 R =
      Complex.exp (shearZ σ (angularChange ε p).1*(R:ℂ)) := by
    rw [angularChange_apply]
    unfold plusPhase shearZ
    rw [Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold uncutXYWeight uncutStepWeight angularUncutWeight
  rw [show (4*ε^2:ℝ)= (2*ε)^2 by ring,Complex.ofReal_pow,← hD,← hE]
  have hC : ((2*ε:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h1 := stepDenominator_ne (show 0 < σ/2 by positivity) p.1
  have h2 := stepDenominator_ne (show 0 < σ/2 by positivity) p.2
  field_simp [hC,h1,h2] <;> ring

theorem uncutXYOperator_eq_angular {d : ℕ} {ε : ℝ} (hε : 0 < ε) (R : ℝ) {σ : ℝ}
    (hσ : 0 < σ) (p : ℝ × ℝ) :
    uncutXYOperator (d:=d) ε R hσ p =
      (4*ε^2:ℝ) • angularUncutOperator ε R hσ (angularChange ε p) := by
  unfold uncutXYOperator angularUncutOperator
  rw [uncutXYWeight_eq_angular hε hσ,← smul_smul]
  rfl

theorem angularUncutOperator_integrable {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (R : ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    Integrable (angularUncutOperator (d:=d) ε R hσ) (volume : Measure (ℝ × ℝ)) := by
  let A := angularUncutOperator (d:=d) ε R hσ
  have hC : (4*ε^2:ℝ) ≠ 0 := by positivity
  have h1 := uncutXYOperator_integrable hd hε R hσ
  have hcomp : Integrable (A ∘ angularChange ε) := by
    apply (integrable_smul_iff hC _).mp
    exact h1.congr (ae_of_all _ (fun p => uncutXYOperator_eq_angular hε R hσ p))
  have hm : Measurable (angularChange ε) := (angularChange ε).continuous_of_finiteDimensional.measurable
  have hmap : Integrable A (Measure.map (angularChange ε) volume) :=
    (integrable_map_measure (angularUncutOperator_continuous (d:=d) hε R hσ).aestronglyMeasurable hm.aemeasurable).mpr hcomp
  rw [angularChange_map hε] at hmap
  exact (integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top).mp hmap

/-- Literal paper (4.3), with both damped step inversions and the real
Jacobian, and absolute convergence in the complete operator norm.
The right side is the actual two-variable Bochner integral. -/
theorem physical_inverse_cutoff_eq_4_3 {d : ℕ} (hd : 0 < d) {ε σ R : ℝ}
    (hε : 0 < ε) (hσ : 0 < σ) (hR : 0 < R) :
    Integrable (angularUncutOperator (d:=d) ε R hσ) (volume : Measure (ℝ × ℝ)) ∧
      paperCutOperator (d:=d) ε hR =
        (ε/(2*Real.pi^2):ℝ) • ∫ p : ℝ × ℝ, angularUncutOperator ε R hσ p := by
  refine ⟨angularUncutOperator_integrable hd hε R hσ,?_⟩
  rw [cutOperator_eq_uncutXY hd hε hσ hR]
  simp_rw [uncutXYOperator_eq_angular hε R hσ]
  rw [integral_smul,angularChange_integral hε _ (angularUncutOperator_continuous hε R hσ),smul_smul]
  congr 1
  field_simp [hε.ne',Real.pi_ne_zero] <;> ring

#print axioms uncutXYOperator_integrable
#print axioms normalizedUncut_tendsto
#print axioms cutOperator_eq_uncutXY
#print axioms angularUncutOperator_integrable
#print axioms physical_inverse_cutoff_eq_4_3
end Flandrin.InverseCutoff

