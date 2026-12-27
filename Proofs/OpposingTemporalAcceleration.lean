module
public import OpposingTemporalCompact

@[expose] public section

/-!
The derivatives along the moving center are ordinary first and second
derivatives, evaluated on its velocity and acceleration. Bounds are
expressed in the product norm of the physical coordinates (w,z,t).
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open scoped ContDiff

def velocity (y : ℝ → Plane) (w : ℝ) : ℝ × Plane := (1,deriv y w)
def acceleration (y : ℝ → Plane) (w : ℝ) : ℝ × Plane := (0,deriv (deriv y) w)
def speed (Y : ℝ) (y : ℝ → Plane) (w : ℝ) :=
  ‖velocity y w‖ ≤ Y ∧ ‖acceleration y w‖ ≤ Y

variable {F : Family} {y : ℝ → Plane} {Y C p w : ℝ} {z : Plane}

theorem velocity_deriv (hy : ContDiff ℝ ∞ y) (w : ℝ) :
    HasDerivAt (velocity y) (acceleration y w) w := by
  have hd : ContDiff ℝ ∞ (deriv y) :=
    (hy.fderiv_right (m:=∞) (by simp)).clm_apply (contDiff_const (c:=(1:ℝ)))
  exact HasDerivAt.prodMk (hasDerivAt_const w 1) ((hd.differentiable (by simp)) w).hasDerivAt

theorem travel_twice (hf : SmoothFamily F) (hy : ContDiff ℝ ∞ y) (w : ℝ) (z : Plane) :
    travel y (travel y F) w z =
      fderiv ℝ (fderiv ℝ (Function.uncurry F)) (w,z) (velocity y w) (velocity y w) +
      fderiv ℝ (Function.uncurry F) (w,z) (acceleration y w) := by
  let p := z-y w
  have he : y w+p=z := add_sub_cancel _ _
  have h₁ := travel.deriv (travel.smooth hf hy) hy w p
  have h₂ := (((hf.fderiv_right (m:=∞) (by simp)).differentiable (by simp))
    (w,y w+p)).hasFDerivAt.comp_hasDerivAt (f:=fun s => (s,y s+p)) w
      (HasDerivAt.prodMk (hasDerivAt_id' w)
        (((hy.differentiable (by simp)) w).hasDerivAt.add_const p))
  have h₃ := h₂.clm_apply (velocity_deriv hy w)
  have h₄ := h₁.unique h₃
  simp only [Function.comp_apply,he] at h₄
  exact h₄

def differential_bounds (C p : ℝ) (F : Family) (w : ℝ) (z : Plane) :=
  ‖F w z‖ ≤ C ∧ ‖fderiv ℝ (Function.uncurry F) (w,z)‖ ≤ C*p ∧
    ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (w,z)‖ ≤ C*p^2

theorem travel_estimates (hf : SmoothFamily F) (hy : ContDiff ℝ ∞ y)
    (hC : 0 ≤ C) (hp : 1 ≤ p) (hY : 1 ≤ Y) (hv : speed Y y w)
    (hd : differential_bounds C p F w z) :
    ‖F w z‖ ≤ 2*Y^2*C ∧ ‖travel y F w z‖ ≤ 2*Y^2*C*p ∧
      ‖travel y (travel y F) w z‖ ≤ 2*Y^2*C*p^2 := by
  let D := fderiv ℝ (Function.uncurry F) (w,z)
  let E := fderiv ℝ (fderiv ℝ (Function.uncurry F)) (w,z)
  have h₁ := (D.le_of_opNorm_le hd.2.1 (velocity y w)).trans
    (mul_le_mul_of_nonneg_left hv.1 (by positivity))
  have h₂ := (D.le_of_opNorm_le hd.2.1 (acceleration y w)).trans
    (mul_le_mul_of_nonneg_left hv.2 (by positivity))
  have h₃ := (E.le_of_opNorm_le hd.2.2 (velocity y w)).trans
    (mul_le_mul_of_nonneg_left hv.1 (by positivity))
  have h₄ := ((E (velocity y w)).le_of_opNorm_le h₃ (velocity y w)).trans
    (mul_le_mul_of_nonneg_left hv.1 (by positivity))
  have hy₂ := le_self_pow₀ hY (by decide : 2 ≠ (0:ℕ))
  have hp₂ := le_self_pow₀ hp (by decide : 2 ≠ (0:ℕ))
  refine ⟨hd.1.trans ?_,h₁.trans ?_,?_⟩
  · exact le_mul_of_one_le_left hC (by linarith)
  · nlinarith only [mul_le_mul_of_nonneg_left hy₂ (show 0 ≤ C*p by positivity),
      show 0 ≤ C*p*Y^2 by positivity]
  · rw [travel_twice hf hy]
    refine (norm_add_le _ _).trans ((add_le_add h₄ h₂).trans ?_)
    have h := mul_le_mul_of_nonneg_left (mul_le_mul hp₂ hy₂ (by positivity) (by positivity)) hC
    nlinarith only [h]

end Flandrin.OpposingTemporal.Stationary
