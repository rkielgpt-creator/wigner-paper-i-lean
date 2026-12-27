module
public import ShearGeometry
public import InverseWeightedWeylDot
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Tactic

@[expose] public section

/-! Paper I supplement §4.1: exact physical Q± level sets are null
at the required R>0, and the damped Gaussian symbol has an actual L¹
majorant on the original product phase space. This file constructs the
frequency-dependent physical bounded operator and proves its norm
continuity, not its separate sharp Gaussian norm identity (4.1). -/
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Set Filter Complex Real Finset
open scoped Topology ComplexInnerProductSpace BigOperators

def paperB (ε : ℝ) : ℝ := 1 + ε^2/4

def paperQPlus {d : ℕ} (ε : ℝ) (z : PhaseX d) : ℝ := shearS (paperB ε) z + ε*shearT z

def paperQMinus {d : ℕ} (ε : ℝ) (z : PhaseX d) : ℝ := shearS (paperB ε) z - ε*shearT z

theorem paperB_ge_one (ε : ℝ) : 1 ≤ paperB ε := by unfold paperB; linarith [sq_nonneg ε]

theorem paperB_pos (ε : ℝ) : 0 < paperB ε := zero_lt_one.trans_le (paperB_ge_one ε)

theorem paperQPlus_continuous {d : ℕ} (ε : ℝ) : Continuous (paperQPlus (d:=d) ε) := by
  unfold paperQPlus shearS shearT; fun_prop

theorem paperQMinus_continuous {d : ℕ} (ε : ℝ) : Continuous (paperQMinus (d:=d) ε) := by
  unfold paperQMinus shearS shearT; fun_prop

theorem paperQ_sum {d : ℕ} (ε : ℝ) (z : PhaseX d) :
    paperQPlus ε z + paperQMinus ε z = 2*shearS (paperB ε) z := by
  unfold paperQPlus paperQMinus; ring

theorem paperQPlus_tilt {d : ℕ} (ε : ℝ) (z : PhaseX d) :
    paperQPlus ε z = quadraticWindow (fun _=>1) (tiltPhase (ε/2) z) := by
  rw [tilted_energy]
  unfold paperQPlus paperB
  have h : (ε/2)^2=ε^2/4 := by ring
  rw [h, show 2*(ε/2)=ε by ring]

theorem paperQMinus_tilt {d : ℕ} (ε : ℝ) (z : PhaseX d) :
    paperQMinus ε z = quadraticWindow (fun _=>1) (tiltPhase (-(ε/2)) z) := by
  rw [tilted_energy]
  unfold paperQMinus paperB
  have h : (-(ε/2))^2=ε^2/4 := by ring
  rw [h, show 2*(-(ε/2))= -ε by ring,neg_mul,←sub_eq_add_neg]

/-- Only a linear coordinate identification is needed for nullity. Haar
measure is pushed forward under this actual invertible real map; we do
not incorrectly identify the supremum norm on a plain Pi with its
Euclidean norm. -/
def roundCoordinates (d : ℕ) : PhaseX d ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d ⊕ Fin d) :=
  (splitP d).trans (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ⊕ Fin d => ℝ)).symm.toLinearEquiv

theorem roundCoordinates_inl {d : ℕ} (z : PhaseX d) (i : Fin d) :
    roundCoordinates d z (Sum.inl i) = (z i).1 := rfl

theorem roundCoordinates_inr {d : ℕ} (z : PhaseX d) (i : Fin d) :
    roundCoordinates d z (Sum.inr i) = (z i).2 := rfl

theorem round_level_null {d : ℕ} {R : ℝ} (hR : 0 < R) :
    (phaseVolume d) {z : PhaseX d | quadraticWindow (fun _=>1) z=R} = 0 := by
  let e := roundCoordinates d
  letI : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  haveI : Measure.IsAddHaarMeasure (phaseVolume d) := by
    change Measure.IsAddHaarMeasure (volume : Measure (PhaseX d))
    infer_instance
  haveI : Measure.IsAddHaarMeasure ((phaseVolume d).map e) := inferInstance
  have hs : {z : PhaseX d | quadraticWindow (fun _=>1) z=R} =
      e ⁻¹' Metric.sphere (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d)) (Real.sqrt R) := by
    ext z
    rw [Set.mem_preimage, EuclideanSpace.sphere_zero_eq _ (Real.sqrt_nonneg R)]
    change quadraticWindow (fun _=>1) z = R ↔ (∑ j, (roundCoordinates d z j)^2) = (Real.sqrt R)^2
    rw [Fintype.sum_sum_type, Real.sq_sqrt hR.le]
    simp only [roundCoordinates_inl, roundCoordinates_inr, quadraticWindow, one_mul, Finset.sum_add_distrib]
  rw [hs, ← Measure.map_apply (show Measurable e from e.toContinuousLinearEquiv.continuous.measurable) Metric.isClosed_sphere.measurableSet]
  exact Measure.addHaar_sphere_of_ne_zero ((phaseVolume d).map e) 0 (Real.sqrt_pos.mpr hR).ne'

theorem tilt_preserves_phase {d : ℕ} (h : ℝ) :
    MeasurePreserving (tiltPhase (d:=d) h) (phaseVolume d) (phaseVolume d) := by
  have he : (sympP (tiltMatrix d h) (tilt_symplectic d h) : PhaseX d → PhaseX d) = tiltPhase h :=
    funext (tilt_phase_eq h)
  rw [← he]
  exact sympP_preserving _ _

theorem paperQPlus_level_null {d : ℕ} (ε : ℝ) {R : ℝ} (hR : 0 < R) :
    (phaseVolume d) {z : PhaseX d | paperQPlus ε z = R} = 0 := by
  have hs : {z : PhaseX d | paperQPlus ε z=R} =
      (tiltPhase (ε/2)) ⁻¹' {z : PhaseX d | quadraticWindow (fun _=>1) z=R} := by
    ext z; change paperQPlus ε z=R ↔ quadraticWindow (fun _=>1) (tiltPhase (ε/2) z)=R
    rw [paperQPlus_tilt]
  have hm : MeasurableSet {z : PhaseX d | quadraticWindow (fun _=>1) z = R} := by
    apply (isClosed_eq (by unfold quadraticWindow; fun_prop) continuous_const).measurableSet
  have hp := tilt_preserves_phase (d:=d) (ε/2)
  rw [hs, ← Measure.map_apply hp.measurable hm, hp.map_eq]
  exact round_level_null hR

theorem paperQMinus_level_null {d : ℕ} (ε : ℝ) {R : ℝ} (hR : 0 < R) :
    (phaseVolume d) {z : PhaseX d | paperQMinus ε z = R} = 0 := by
  have hs : {z : PhaseX d | paperQMinus ε z=R} =
      (tiltPhase (-(ε/2))) ⁻¹' {z : PhaseX d | quadraticWindow (fun _=>1) z=R} := by
    ext z; change paperQMinus ε z=R ↔ quadraticWindow (fun _=>1) (tiltPhase (-(ε/2)) z)=R
    rw [paperQMinus_tilt]
  have hm : MeasurableSet {z : PhaseX d | quadraticWindow (fun _=>1) z = R} := by
    apply (isClosed_eq (by unfold quadraticWindow; fun_prop) continuous_const).measurableSet
  have hp := tilt_preserves_phase (d:=d) (-(ε/2))
  rw [hs, ← Measure.map_apply hp.measurable hm, hp.map_eq]
  exact round_level_null hR

theorem paper_levels_ae_avoid {d : ℕ} (ε : ℝ) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ z ∂phaseVolume d, R-paperQPlus ε z ≠ 0 ∧ R-paperQMinus ε z ≠ 0 := by
  have hp : ∀ᵐ z ∂phaseVolume d, paperQPlus ε z ≠ R := by
    rw [ae_iff]
    simpa only [ne_eq,not_not] using paperQPlus_level_null (d:=d) ε hR
  have hm : ∀ᵐ z ∂phaseVolume d, paperQMinus ε z ≠ R := by
    rw [ae_iff]
    simpa only [ne_eq,not_not] using paperQMinus_level_null (d:=d) ε hR
  filter_upwards [hp,hm] with z hz hz'
  exact ⟨sub_ne_zero.mpr hz.symm,sub_ne_zero.mpr hz'.symm⟩

theorem shear_gaussian_integrable {d : ℕ} {σ b : ℝ} (hσ : 0 < σ) (hb : 0 < b) :
    Integrable (fun z : PhaseX d => Real.exp (-σ*shearS b z)) (phaseVolume d) := by
  have hpair : Integrable (fun p : ℝ × ℝ => Real.exp (-σ*p.1^2)*Real.exp (-(σ*b)*p.2^2))
      ((volume : Measure ℝ).prod volume) :=
    (integrable_exp_neg_mul_sq hσ).mul_prod (integrable_exp_neg_mul_sq (mul_pos hσ hb))
  have hpi : Integrable (fun z : PhaseX d => ∏ i,
      Real.exp (-σ*(z i).1^2)*Real.exp (-(σ*b)*(z i).2^2)) (phaseVolume d) :=
    Integrable.fintype_prod (fun _ => hpair)
  refine hpi.congr (ae_of_all _ fun z => ?_)
  simp only [shearS]
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Real.exp_add]
  congr 1
  ring

/-- The exact symbol in (4.1)–(4.4). `τ,t` are angular frequencies,
σ is the fixed positive real part of the manuscript's s. -/
def dampedShearSymbol {d : ℕ} (b σ τ t : ℝ) (z : PhaseX d) : ℂ :=
  Complex.exp (-((σ : ℂ)+(τ : ℂ)*I)*(shearS b z : ℂ)-I*(t : ℂ)*(shearT z : ℂ))

theorem dampedShearSymbol_norm {d : ℕ} (b σ τ t : ℝ) (z : PhaseX d) :
    ‖dampedShearSymbol b σ τ t z‖ = Real.exp (-σ*shearS b z) := by
  unfold dampedShearSymbol
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,Complex.mul_im] <;> ring

theorem dampedShearSymbol_integrable {d : ℕ} {b σ : ℝ} (hb : 0 < b) (hσ : 0 < σ) (τ t : ℝ) :
    Integrable (dampedShearSymbol (d:=d) b σ τ t) (phaseVolume d) := by
  have hc : Continuous (dampedShearSymbol (d:=d) b σ τ t) := by unfold dampedShearSymbol shearS shearT; fun_prop
  exact (shear_gaussian_integrable hσ hb).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun z => (dampedShearSymbol_norm b σ τ t z).le)

def dampedShearOperator {d : ℕ} {b σ : ℝ} (hb : 0 < b) (hσ : 0 < σ) (τ t : ℝ) : Operator d :=
  weightedWeyl (dampedShearSymbol b σ τ t) (dampedShearSymbol_integrable hb hσ τ t)

theorem dampedShearOperator_pair {d : ℕ} {b σ : ℝ} (hb : 0 < b) (hσ : 0 < σ) (τ t : ℝ)
    (F G : PhysicalH d) :
    ⟪G,dampedShearOperator hb hσ τ t F⟫ =
      ∫ z, dampedShearSymbol b σ τ t z * wignerPhase F G z ∂phaseVolume d :=
  weightedWeyl_pair _ _ _ _

theorem dampedShearOperator_continuous {d : ℕ} {b σ : ℝ} (hb : 0 < b) (hσ : 0 < σ) :
    Continuous (fun p : ℝ × ℝ => dampedShearOperator (d:=d) hb hσ p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply weightedWeyl_tendsto (fun q : ℝ × ℝ => dampedShearSymbol b σ q.1 q.2)
    (dampedShearSymbol b σ p.1 p.2) (fun q => dampedShearSymbol_integrable hb hσ q.1 q.2)
    (dampedShearSymbol_integrable hb hσ p.1 p.2) (fun z => Real.exp (-σ*shearS b z))
    (shear_gaussian_integrable hσ hb)
  · exact fun q => ae_of_all _ fun z => (dampedShearSymbol_norm b σ q.1 q.2 z).le
  · exact ae_of_all _ fun z => by
      have h : Continuous (fun q : ℝ × ℝ => dampedShearSymbol b σ q.1 q.2 z) := by
        unfold dampedShearSymbol; fun_prop
      exact h.continuousAt.tendsto

#print axioms round_level_null
#print axioms paperQPlus_level_null
#print axioms paperQMinus_level_null
#print axioms paper_levels_ae_avoid
#print axioms shear_gaussian_integrable
#print axioms dampedShearOperator_pair
#print axioms dampedShearOperator_continuous
end Flandrin.InverseCutoff
