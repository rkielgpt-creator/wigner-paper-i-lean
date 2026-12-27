module
public import OpposingTemporalRaw

@[expose] public section

/-!
Uniform two-derivative estimates for a function evaluated on the graph
w ↦ (z(w),w). The norm bounds required here concern functions of the two
independent physical variables, before any critical branch is selected.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open scoped ContDiff

def graph (z : ℝ → ℝ) (w : ℝ) : Plane := (z w,w)
def tangent (z : ℝ → ℝ) (w : ℝ) : Plane := (deriv z w,1)
def bending (z : ℝ → ℝ) (w : ℝ) : Plane := (deriv (deriv z) w,0)
def composeGraph (f : ℝ → ℝ → ℝ) (z : ℝ → ℝ) (w : ℝ) := f (z w) w

def bounded₂ (D : ℝ) (f : ℝ → ℝ → ℝ) (z w : ℝ) :=
  |f z w| ≤ D ∧ ‖fderiv ℝ (Function.uncurry f) (z,w)‖ ≤ D ∧
    ‖fderiv ℝ (fderiv ℝ (Function.uncurry f)) (z,w)‖ ≤ D

variable {D Y w : ℝ} {f : ℝ → ℝ → ℝ} {z : ℝ → ℝ}

theorem graph_deriv (hz : ContDiff ℝ ∞ z) (w : ℝ) :
    HasDerivAt (graph z) (tangent z w) w :=
  HasDerivAt.prodMk ((hz.differentiable (by simp)) w).hasDerivAt (hasDerivAt_id' w)

theorem tangent_deriv (hz : ContDiff ℝ ∞ z) (w : ℝ) :
    HasDerivAt (tangent z) (bending z w) w :=
  HasDerivAt.prodMk (((smooth_deriv hz).differentiable (by simp)) w).hasDerivAt
    (hasDerivAt_const w 1)

theorem graph_chain (hf : smooth f) (hz : ContDiff ℝ ∞ z) (w : ℝ) :
    deriv (composeGraph f z) w =
      fderiv ℝ (Function.uncurry f) (graph z w) (tangent z w) :=
  (((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt w (graph_deriv hz w)).deriv

theorem graph_second (hf : smooth f) (hz : ContDiff ℝ ∞ z) (w : ℝ) :
    deriv (deriv (composeGraph f z)) w =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (graph z w) (tangent z w) (tangent z w) +
      fderiv ℝ (Function.uncurry f) (graph z w) (bending z w) := by
  rw [show deriv (composeGraph f z) = fun w =>
    fderiv ℝ (Function.uncurry f) (graph z w) (tangent z w) from funext (graph_chain hf hz)]
  have hd := (((hf.fderiv_right (m:=∞) (by simp)).differentiable (by simp))
    _).hasFDerivAt.comp_hasDerivAt w (graph_deriv hz w)
  exact (hd.clm_apply (tangent_deriv hz w)).deriv

theorem graph_bounds (hf : smooth f) (hz : ContDiff ℝ ∞ z)
    (hD : 0 ≤ D) (hY : 1 ≤ Y)
    (hv : ‖tangent z w‖ ≤ Y) (ha : ‖bending z w‖ ≤ Y)
    (hb : bounded₂ D f (z w) w) :
    |composeGraph f z w| ≤ 2*D*Y^2 ∧
    |deriv (composeGraph f z) w| ≤ 2*D*Y^2 ∧
    |deriv (deriv (composeGraph f z)) w| ≤ 2*D*Y^2 := by
  let F := fderiv ℝ (Function.uncurry f) (graph z w)
  let T := fderiv ℝ (fderiv ℝ (Function.uncurry f)) (graph z w)
  have h₁ := (F.le_of_opNorm_le hb.2.1 _).trans (mul_le_mul_of_nonneg_left hv hD)
  have h₂ := (F.le_of_opNorm_le hb.2.1 _).trans (mul_le_mul_of_nonneg_left ha hD)
  have h₃ := (T.le_of_opNorm_le hb.2.2 _).trans (mul_le_mul_of_nonneg_left hv hD)
  have h₄ := ((T _).le_of_opNorm_le h₃ _).trans (mul_le_mul_of_nonneg_left hv (by positivity))
  have h₅ := mul_le_mul_of_nonneg_left (le_self_pow₀ hY (by decide : 2 ≠ (0:ℕ))) hD
  have h₆ := mul_le_mul_of_nonneg_left hY hD
  rw [graph_second hf hz,graph_chain hf hz,← Real.norm_eq_abs (F _),← Real.norm_eq_abs (_+_)]
  exact ⟨hb.1.trans (by nlinarith),h₁.trans (by nlinarith),
    (norm_add_le _ _).trans ((add_le_add h₄ h₂).trans (by nlinarith))⟩

end Flandrin.OpposingTemporal.Stationary
