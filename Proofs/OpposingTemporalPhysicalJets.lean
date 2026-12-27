module
public import OpposingTemporalFirst

@[expose] public section

/-!
A two-derivative algebra for explicit real functions of the independent
variables (z,w). Norm bounds on the scalar component derivatives control
the Fréchet bounds in the graph estimate.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open scoped ContDiff

abbrev RealMap := Plane → ℝ
def directional (f : RealMap) (v p : Plane) := fderiv ℝ f p v

structure Envelope (D : ℝ) (p : Plane) (f : RealMap) : Prop where
  smooth : ContDiff ℝ ∞ f
  value : |f p| ≤ D
  grad : ∀ v, |directional f v p| ≤ D*‖v‖
  hess : ∀ v u, |directional (directional f v) u p| ≤ D*‖v‖*‖u‖

variable {f g : RealMap} {A B : ℝ} {p : Plane}

theorem directional.smooth (hf : ContDiff ℝ ∞ f) (v : Plane) :
    ContDiff ℝ ∞ (directional f v) :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem directional.second (hf : ContDiff ℝ ∞ f) (v u p : Plane) :
    directional (directional f v) u p = fderiv ℝ (fderiv ℝ f) p u v := by
  unfold directional
  rw [fderiv_clm_apply ((hf.fderiv_right (m:=∞) (by simp)).differentiable (by simp) p)
    (differentiableAt_const v)]
  simp

theorem directional.add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : Plane) :
    directional (f+g) v = directional f v + directional g v := by
  funext q
  simp [directional,fderiv_add (hf.differentiable (by simp) q) (hg.differentiable (by simp) q)]

theorem directional.neg (f : RealMap) (v : Plane) : directional (-f) v = -directional f v := by
  funext q
  simp [directional]

theorem directional.mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : Plane) :
    directional (f*g) v = directional f v*g + f*directional g v := by
  funext q
  simp [directional,fderiv_mul (hf.differentiable (by simp) q) (hg.differentiable (by simp) q)]
  ring

namespace Envelope

theorem nonneg (h : Envelope A p f) : 0 ≤ A := (abs_nonneg _).trans h.value

theorem of_bounds {f : ℝ → ℝ → ℝ} (hf : Stationary.smooth f) (h : bounded₂ A f p.1 p.2) :
    Envelope A p (Function.uncurry f) := by
  refine ⟨hf,h.1,fun v => ?_,fun v u => ?_⟩
  · rw [← Real.norm_eq_abs]
    exact ContinuousLinearMap.le_of_opNorm_le _ h.2.1 v
  · rw [directional.second hf,← Real.norm_eq_abs,mul_right_comm]
    exact ContinuousLinearMap.le_of_opNorm_le _
      (ContinuousLinearMap.le_of_opNorm_le _ h.2.2 u) v

theorem bounds {f : ℝ → ℝ → ℝ} (h : Envelope A p (Function.uncurry f)) :
    bounded₂ A f p.1 p.2 := by
  refine ⟨h.value,ContinuousLinearMap.opNorm_le_bound _ h.nonneg (fun v => ?_),
    ContinuousLinearMap.opNorm_le_bound _ h.nonneg (fun u =>
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg h.nonneg (norm_nonneg _)) (fun v => ?_))⟩
  · rw [Real.norm_eq_abs]
    exact h.grad v
  · rw [Real.norm_eq_abs,mul_right_comm]
    have h' := h.hess v u
    rw [directional.second h.smooth] at h'
    exact h'

theorem increase (h : Envelope A p f) (hb : A ≤ B) : Envelope B p f :=
  ⟨h.smooth,h.value.trans hb,fun v =>
    (h.grad v).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)),fun v u =>
    (h.hess v u).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) (norm_nonneg _))⟩

theorem neg (h : Envelope A p f) : Envelope A p (-f) := by
  refine ⟨h.smooth.neg,by simpa using h.value,fun v => ?_,fun v u => ?_⟩
  · simpa only [directional.neg,Pi.neg_apply,abs_neg] using h.grad v
  · simpa only [directional.neg,Pi.neg_apply,abs_neg] using h.hess v u

theorem add (h : Envelope A p f) (k : Envelope B p g) : Envelope (A+B) p (f+g) := by
  refine ⟨h.smooth.add k.smooth,(abs_add_le _ _).trans (add_le_add h.value k.value),
    fun v => ?_,fun v u => ?_⟩
  · rw [directional.add h.smooth k.smooth,Pi.add_apply,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.grad v) (k.grad v))
  · rw [directional.add h.smooth k.smooth,directional.add
      (directional.smooth h.smooth v) (directional.smooth k.smooth v),Pi.add_apply,add_mul,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.hess v u) (k.hess v u))

theorem mul (h : Envelope A p f) (k : Envelope B p g) : Envelope (4*A*B) p (f*g) := by
  have ha := h.nonneg
  have hb := k.nonneg
  have prod {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x*y| ≤ X*Y := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  refine ⟨h.smooth.mul k.smooth,(prod h.value k.value).trans ?_,fun v => ?_,fun v u => ?_⟩
  · nlinarith only [mul_nonneg ha hb]
  · rw [directional.mul h.smooth k.smooth,Pi.add_apply]
    exact (abs_add_le _ _).trans ((add_le_add (prod (h.grad v) k.value)
      (prod h.value (k.grad v))).trans (by nlinarith only [show 0 ≤ A*B*‖v‖ by positivity]))
  · have hf := directional.smooth h.smooth v
    have hg := directional.smooth k.smooth v
    rw [directional.mul h.smooth k.smooth,directional.add (f:=directional f v*g) (g:=f*directional g v) (hf.mul k.smooth) (h.smooth.mul hg),
      directional.mul hf k.smooth,directional.mul h.smooth hg]
    simp only [Pi.add_apply,Pi.mul_apply]
    exact (abs_add_le _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add (prod (h.hess v u) k.value)
        (prod (h.grad v) (k.grad u))))
      ((abs_add_le _ _).trans (add_le_add (prod (h.grad u) (k.grad v))
        (prod h.value (k.hess v u))))).trans (le_of_eq (by ring)))

end Envelope
end Flandrin.OpposingTemporal.Stationary
