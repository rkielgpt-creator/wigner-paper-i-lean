module
public import OpposingTemporalCriticalBranch
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
Commutation of the two derivatives in the (frequency, input energy) plane.
A smooth scalar function determines the mixed two-jet used in the critical
ratio argument. Its derivatives are not independent assumptions.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open scoped ContDiff

abbrev smooth (f : ℝ → ℝ → ℝ) := ContDiff ℝ ∞ (Function.uncurry f)

variable {f : ℝ → ℝ → ℝ}

theorem smooth.slice (hf : smooth f) (x w : ℝ) :
    HasDerivAt (fun s => f s w) (du f x w) x ∧ HasDerivAt (f x) (dw f x w) w := by
  have hd := hf.differentiable (by simp)
  have hx := (hd (x,w)).hasFDerivAt.comp_hasDerivAt x
    (HasDerivAt.prodMk (hasDerivAt_id' x) (hasDerivAt_const x w))
  have hw := (hd (x,w)).hasFDerivAt.comp_hasDerivAt w
    (HasDerivAt.prodMk (hasDerivAt_const w x) (hasDerivAt_id' w))
  exact ⟨hx.differentiableAt.hasDerivAt,hw.differentiableAt.hasDerivAt⟩

theorem smooth.du_eq (hf : smooth f) :
    Function.uncurry (du f) = grad (Function.uncurry f) true := by
  funext z
  exact (((hf.differentiable (by simp)) z).hasFDerivAt.comp_hasDerivAt z.1
    (HasDerivAt.prodMk (hasDerivAt_id' z.1) (hasDerivAt_const z.1 z.2))).deriv

theorem smooth.dw_eq (hf : smooth f) :
    Function.uncurry (dw f) = grad (Function.uncurry f) false := by
  funext z
  exact (((hf.differentiable (by simp)) z).hasFDerivAt.comp_hasDerivAt z.2
    (HasDerivAt.prodMk (hasDerivAt_const z.2 z.1) (hasDerivAt_id' z.2))).deriv

theorem smooth.grad (hf : smooth f) (i : Bool) :
    ContDiff ℝ ∞ (Stationary.grad (Function.uncurry f) i) :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem smooth.left (hf : smooth f) : smooth (du f) := by
  unfold smooth
  rw [hf.du_eq]
  exact hf.grad true

theorem smooth.right (hf : smooth f) : smooth (dw f) := by
  unfold smooth
  rw [hf.dw_eq]
  exact hf.grad false

theorem smooth.schwarz (hf : smooth f) : du (dw f) = dw (du f) := by
  have h (i j : Bool) (z : Plane) :
      Stationary.grad (Stationary.grad (Function.uncurry f) i) j z =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) z (axis j) (axis i) := by
    have hd := ((hf.fderiv_right (m:=∞) (by simp)).differentiable (by simp)) z
    unfold Stationary.grad
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have he : Function.uncurry (du (dw f)) = Function.uncurry (dw (du f)) := by
    rw [hf.right.du_eq,hf.left.dw_eq,hf.dw_eq,hf.du_eq]
    funext z
    rw [h,h]
    exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  exact funext fun x => funext fun w => congrFun he (x,w)

def mixedJet (hf : smooth f) (x : ℝ) : TwoJet where
  val := du f x
  d := du (dw f) x
  dd := du (dw (dw f)) x
  deriv := fun w => by rw [hf.schwarz]; exact (hf.left.slice x w).2
  deriv₂ := fun w => by rw [hf.right.schwarz]; exact (hf.right.left.slice x w).2

end Flandrin.OpposingTemporal.Stationary
