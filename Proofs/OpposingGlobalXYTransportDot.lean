module
public import OpposingGlobalAxisSeparationDot
public import ShearVacuumMask
public import Mathlib.Tactic

@[expose] public section

/-! Literal change of variables linking the author's checked
normalized-frequency Gaussian removal with the global angular
partition. No singular Radon, Cauchy dyadic, or caustic estimate is
assumed proved. The exact finite-cutoff Schwartz bounds needed by
the local lanes remain visible hypotheses. -/
noncomputable section
namespace Flandrin.OpposingGlobal
open MeasureTheory Complex Filter Set FixedCount ShearVacuum
open Flandrin.InverseCutoff Wigner.Opposing.Tube
open scoped Topology ComplexInnerProductSpace

/-- Pull back a real angular multiplier into the author's Mathlib
normalized coordinates. The corresponding manuscript physical
frequencies are 2π times the two normalized coordinates. -/
def normalizedPullback (ε : ℝ) (m : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  ((m (angularChange ε p):ℝ):ℂ)

theorem angularAxisX_change {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ) :
    angularAxisX ε (angularChange ε p) = 2*Real.pi*p.1 := by
  rw [angularAxisX, angularChange_apply]
  field_simp [hε.ne'] <;> ring

theorem angularAxisY_change {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ) :
    angularAxisY ε (angularChange ε p) = 2*Real.pi*p.2 := by
  rw [angularAxisY, angularChange_apply]
  field_simp [hε.ne'] <;> ring

theorem smallSquare_change {ε wide : ℝ} (hε : 0<ε) (hw : 0<wide) (p : ℝ × ℝ) :
    smallSquareMask ε hw (angularChange ε p) =
      centeredBump wide hw (2*Real.pi*p.1)*centeredBump wide hw (2*Real.pi*p.2) := by
  rw [smallSquareMask,angularAxisX_change hε,angularAxisY_change hε]

theorem residualX_change {ε wide narrow : ℝ} (hε : 0<ε) (hw : 0<wide)
    (hn : 0<narrow) (p : ℝ × ℝ) :
    residualXMask ε hw hn (angularChange ε p) =
      (1-centeredBump wide hw (2*Real.pi*p.1))*centeredBump narrow hn (2*Real.pi*p.2) := by
  rw [residualXMask,angularAxisX_change hε,angularAxisY_change hε]

theorem residualY_change {ε wide narrow : ℝ} (hε : 0<ε) (hw : 0<wide)
    (hn : 0<narrow) (p : ℝ × ℝ) :
    residualYMask ε hw hn (angularChange ε p) =
      centeredBump narrow hn (2*Real.pi*p.1)*(1-centeredBump wide hw (2*Real.pi*p.2)) := by
  rw [residualYMask,angularAxisX_change hε,angularAxisY_change hε]

theorem normalizedPullback_continuous {ε : ℝ} {m : ℝ × ℝ → ℝ} (hm : Continuous m) :
    Continuous (normalizedPullback ε m) :=
  Complex.continuous_ofReal.comp (hm.comp (angularChange ε).continuous_of_finiteDimensional)

theorem normalizedPullback_norm_le {ε : ℝ} {m : ℝ × ℝ → ℝ}
    (hM : ∀ p, 0≤m p ∧ m p≤1) (p : ℝ × ℝ) :
    ‖normalizedPullback ε m p‖≤1 := by
  unfold normalizedPullback
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hM _).1]
  exact (hM _).2

theorem physicalAngularMasked_continuous {d : ℕ} {ε : ℝ} (hε : 0<ε)
    (R : ℝ) {σ : ℝ} (hσ : 0<σ) {m : ℝ × ℝ → ℝ} (hm : Continuous m) :
    Continuous (physicalAngularMasked d ε R hσ m) :=
  (Complex.continuous_ofReal.comp hm).smul (angularUncutOperator_continuous hε R hσ)

/-- Exact masked version of the author’s physical inverse normalization.
The two-coordinate Jacobian is 8π²ε, and the weight conversion is
4ε². Thus the final scalar is ε/(2π²), exactly as in (4.3). -/
theorem normalized_masked_integral_eq_angular {d : ℕ} {ε : ℝ} (hε : 0<ε)
    (R : ℝ) {σ : ℝ} (hσ : 0<σ) {m : ℝ × ℝ → ℝ} (hm : Continuous m) :
    (∫ p : ℝ × ℝ, normalizedPullback ε m p • uncutXYOperator (d:=d) ε R hσ p)
      = (ε/(2*Real.pi^2):ℝ) •
          ∫ p : ℝ × ℝ, physicalAngularMasked d ε R hσ m p := by
  let A := physicalAngularMasked d ε R hσ m
  have hA : Continuous A := physicalAngularMasked_continuous hε R hσ hm
  have hpoint (p : ℝ × ℝ) :
      normalizedPullback ε m p • uncutXYOperator (d:=d) ε R hσ p =
        (4*ε^2:ℝ) • A (angularChange ε p) := by
    rw [uncutXYOperator_eq_angular hε R hσ]
    change ((m (angularChange ε p):ℝ):ℂ) •
        ((4*ε^2:ℝ) • angularUncutOperator (d:=d) ε R hσ (angularChange ε p)) =
      (4*ε^2:ℝ) • (((m (angularChange ε p):ℝ):ℂ) •
        angularUncutOperator (d:=d) ε R hσ (angularChange ε p))
    exact smul_comm _ _ _
  rw [show (fun p : ℝ × ℝ =>
    normalizedPullback ε m p • uncutXYOperator (d:=d) ε R hσ p) =
      (fun p => (4*ε^2:ℝ) • A (angularChange ε p)) from funext hpoint,
      integral_smul,angularChange_integral hε A hA,smul_smul]
  change ((4*ε^2)*(8*Real.pi^2*ε)⁻¹:ℝ) • (∫ p, A p) =
    (ε/(2*Real.pi^2):ℝ) • (∫ p, A p)
  congr 1
  field_simp [hε.ne',Real.pi_ne_zero] <;> ring

/-- The exact all-cutoff Schwartz formulation consumed by the author's
Gaussian removal theorem, with the very same angular multiplier and
normalized frequency pullback. This is an explicit analytic INPUT:
it is to be established by the local §5 proof, not assumed as an axiom. -/
def UndampedXYUniformMaskedBound (d : ℕ) (ε : ℝ) (m : ℝ × ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∀ R : ℝ, 1≤R →
    ∀ n : ℕ, ∀ F G : PhysicalH d, IsSchwartzWave F → IsSchwartzWave G →
      ‖∫ p : ℝ × ℝ, normalizedPullback ε m p *
        normalizedXYWeight R⁻¹ R n p * undampedForm ε p F G‖ ≤ C*‖G‖*‖F‖

/-- The checked operator-valued Gaussian average and cutoff limit,
followed by the exact masked Jacobian, consume a uniform undamped
Schwartz pairing estimate and give the actual angular operator
bound needed by the global five-piece partition. -/
theorem localMaskedBound_from_undampedXY {d : ℕ} (hd : 0<d) {ε : ℝ} (hε : 0<ε)
    {m : ℝ × ℝ → ℝ} (hm : Continuous m) (hM : ∀ p, 0≤m p ∧ m p≤1)
    (h : UndampedXYUniformMaskedBound d ε m) : LocalMaskedBound d ε m := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C/(ε/(2*Real.pi^2)),div_nonneg hC (by positivity),?_⟩
  intro R hR
  have hσ : 0<R⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hR)
  have hxy := masked_remove_damping (d:=d) (ε:=ε) (R:=R) hd hε hσ
    (normalizedPullback_continuous (ε:=ε) hm).measurable
    (normalizedPullback_norm_le (ε:=ε) hM) hC (h R hR)
  rw [normalized_masked_integral_eq_angular hε R hσ hm,
      norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0<ε/(2*Real.pi^2))] at hxy
  exact (le_div_iff₀ (by positivity : 0<ε/(2*Real.pi^2))).2 (by simpa only [mul_comm] using hxy)

theorem smallSquareBound_from_undampedXY {d : ℕ} (hd : 0<d) {ε wide : ℝ}
    (hε : 0<ε) (hw : 0<wide)
    (h : UndampedXYUniformMaskedBound d ε (smallSquareMask ε hw)) :
    LocalMaskedBound d ε (smallSquareMask ε hw) :=
  localMaskedBound_from_undampedXY hd hε (smallSquareMask_continuous ε hw)
    (smallSquareMask_bounds ε hw) h

theorem residualXBound_from_undampedXY {d : ℕ} (hd : 0<d) {ε wide narrow : ℝ}
    (hε : 0<ε) (hw : 0<wide) (hn : 0<narrow)
    (h : UndampedXYUniformMaskedBound d ε (residualXMask ε hw hn)) :
    LocalMaskedBound d ε (residualXMask ε hw hn) :=
  localMaskedBound_from_undampedXY hd hε (residualXMask_continuous ε hw hn)
    (residualXMask_bounds ε hw hn) h

theorem residualYBound_from_undampedXY {d : ℕ} (hd : 0<d) {ε wide narrow : ℝ}
    (hε : 0<ε) (hw : 0<wide) (hn : 0<narrow)
    (h : UndampedXYUniformMaskedBound d ε (residualYMask ε hw hn)) :
    LocalMaskedBound d ε (residualYMask ε hw hn) :=
  localMaskedBound_from_undampedXY hd hε (residualYMask_continuous ε hw hn)
    (residualYMask_bounds ε hw hn) h

/-- Global physical norm bound directly from the precise local
finite-cutoff undamped Schwartz estimates and the weighted caustic
estimate. The checked Gaussian removal, exact Jacobian, actual mask
partition and physical compression occur in its proof, not in new
premises. Only the unproved local/caustic analytic inputs remain. -/
theorem opposing_uniform_from_undampedXY_and_tube {d n : ℕ} (hd : 0<d)
    (h4 : d+n=4) (hn₂ : n≤2) {ε δ wide narrow : ℝ} (hε : 0<ε)
    (hδ : 0<δ) (hδwidth : δ≤1/(16*shearB ε))
    (hw : 0<wide) (hn : 0<narrow) (hwn : narrow≤wide/2) (hwgap : wide≤tubeAxisGap ε)
    (hL : UndampedXYUniformMaskedBound d ε (smallSquareMask ε hw))
    (hX : UndampedXYUniformMaskedBound d ε (residualXMask ε hw hn))
    (hY : UndampedXYUniformMaskedBound d ε (residualYMask ε hw hn))
    (hT : WeightedTubeBound ε hδ n) :
    ∃ C : ℝ, 0≤C ∧ ∀ R : ℝ, ∀ hR : 0<R,
      ‖paperCutOperator (d:=d) ε hR‖≤C := by
  exact opposing_uniform_from_unmasked_local_and_tube hd h4 hn₂ hε hδ hδwidth
    hw hn hwn hwgap (smallSquareBound_from_undampedXY hd hε hw hL)
    (residualXBound_from_undampedXY hd hε hw hn hX)
    (residualYBound_from_undampedXY hd hε hw hn hY) hT

#print axioms normalized_masked_integral_eq_angular
#print axioms localMaskedBound_from_undampedXY
#print axioms smallSquareBound_from_undampedXY
#print axioms residualXBound_from_undampedXY
#print axioms residualYBound_from_undampedXY
#print axioms opposing_uniform_from_undampedXY_and_tube
end Flandrin.OpposingGlobal
