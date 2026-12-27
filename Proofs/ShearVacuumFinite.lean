module
public import ShearVacuumWeights
public import ShearVacuumGlobal
@[expose] public section
/-! The local hypotheses reduced to finite Cauchy sums. The actual
scale order, scalar phases and regularizers occur in the functions below. -/
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Complex Filter FixedCount OpposingGlobal
open scoped Real Topology
variable {d : ℕ} {ε w q : ℝ}

abbrev Leg := ℝ → ℕ → ℕ → ℝ → ℂ

def inside (w : ℝ) : Leg := fun R n j =>
  stepApprox (R⁻¹/2) (w/(4*π)) R (cutoffScale n) j

def outside (w : ℝ) : Leg := fun R n _ =>
  outerStep (R⁻¹/2) (w/(4*π)) R (cutoffScale n)

def finiteControl (d : ℕ) (ε : ℝ) (X Y : Leg) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ n j : ℕ, ∀ F G : PhysicalH d,
    IsSchwartzWave F → IsSchwartzWave G →
    ‖pairing ε F G (X R n j) (Y R n j)‖ ≤ C*‖G‖*‖F‖

def legLimit (X : Leg) (χ : ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∀ n : ℕ, WeightLimit (X R n)
    (fun t => (χ t : ℂ)*stepWeight (R⁻¹/2) R (cutoffScale n) t)

def bump (w t : ℝ) := inverseBump (t/(w/(4*π)))

theorem inside_limit (hw : 0 < w) : legLimit (inside w) (bump w) := by
  intro R hR n
  have hr : 0 < R := by linarith
  exact stepApprox_limit (by positivity : 0 < R⁻¹/2)
    (by positivity : 0 < w/(4*π)) R (cutoffScale n)

theorem outside_limit (w : ℝ) : legLimit (outside w) (fun t => 1-bump w t) := by
  intro R hR n
  have hr : 0 < R := by linarith
  simp only [ofReal_sub,ofReal_one]
  exact outerStep_limit (by positivity : 0 < R⁻¹/2) (w/(4*π)) R (cutoffScale_pos n).ne'

theorem mask_from_finite {X Y : Leg} {χ κ : ℝ → ℝ} {m : ℝ × ℝ → ℝ}
    (hx : legLimit X χ) (hy : legLimit Y κ)
    (hm : ∀ p, m (angularChange ε p) = χ p.1 * κ p.2)
    (h : finiteControl d ε X Y) : UndampedXYUniformMaskedBound d ε m := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨Real.exp 1*C,by positivity,fun R hR n F G hF hG => ?_⟩
  have hr : 0 < R := by linarith
  let f := fun t => (χ t : ℂ)*stepWeight (R⁻¹/2) R (cutoffScale n) t
  let g := fun t => (κ t : ℂ)*stepWeight (R⁻¹/2) R (cutoffScale n) t
  have hi : ‖pairing ε F G f g‖ ≤ C*‖G‖*‖F‖ := by
    apply le_of_tendsto (pairing_limit ε hF hG (hx R hR n) (hy R hR n)).norm
    exact Eventually.of_forall fun j => h R hR n j F G hF hG
  have he (p : ℝ × ℝ) : normalizedPullback ε m p * normalizedXYWeight R⁻¹ R n p *
      undampedForm ε p F G = (Real.exp 1:ℂ)*(f p.1*g p.2*undampedForm ε p F G) := by
    unfold normalizedPullback normalizedXYWeight f g
    rw [hm,ofReal_mul,inv_mul_cancel₀ hr.ne']
    ring
  simp_rw [he,integral_const_mul,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  rw [mul_assoc (Real.exp 1),mul_assoc (Real.exp 1)]
  exact mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le

theorem local_from_finite (hε : 0 < ε) (hw : 0 < w) (hq : 0 < q)
    (hL : finiteControl d ε (inside w) (inside w))
    (hX : finiteControl d ε (outside w) (inside q))
    (hY : finiteControl d ε (inside q) (outside w)) :
    UndampedXYUniformMaskedBound d ε (smallSquareMask ε hw) ∧
    UndampedXYUniformMaskedBound d ε (residualXMask ε hw hq) ∧
    UndampedXYUniformMaskedBound d ε (residualYMask ε hw hq) := by
  refine ⟨mask_from_finite (inside_limit hw) (inside_limit hw) ?_ hL,
    mask_from_finite (outside_limit w) (inside_limit hq) ?_ hX,
    mask_from_finite (inside_limit hq) (outside_limit w) ?_ hY⟩
  · intro p
    rw [smallSquare_change hε hw,centeredBump_eq,centeredBump_eq]; rfl
  · intro p
    rw [residualX_change hε hw hq,centeredBump_eq,centeredBump_eq]; rfl
  · intro p
    rw [residualY_change hε hw hq,centeredBump_eq,centeredBump_eq]; rfl

#print axioms local_from_finite
end Flandrin.InverseCutoff
