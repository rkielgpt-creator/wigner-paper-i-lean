module
public import OpposingTemporalTaylor

@[expose] public section

/-!
The physical spatial derivatives vanish at the canonical point. Hence
the first two transport derivatives of i(θ-Ψ), with θ including the Fourier
term, vanish with their spatial derivatives there as well.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open scoped ContDiff

def physical (α γ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (ρ x : ℝ) : RealFamily :=
  phi (temporalPhase α γ φ ρ) x

namespace Model

variable {μ ρ : ℝ} {α γ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}

def center (h : Model μ ρ α γ φ) (x : ℝ) := point h.z h.t x
def phaseValue (h : Model μ ρ α γ φ) (x : ℝ) := value α γ φ ρ h.z h.t x
def residual (h : Model μ ρ α γ φ) (x : ℝ) := exponent (physical α γ φ ρ x) (h.phaseValue x)

theorem center_smooth (h : Model μ ρ α γ φ) (x : ℝ) : ContDiff ℝ ∞ (h.center x) :=
  (h.smoothZ.comp (contDiff_const.prodMk contDiff_id)).prodMk
    (h.smoothT.comp (contDiff_const.prodMk contDiff_id))

theorem physical_smooth (h : Model μ ρ α γ φ) (x : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (physical α γ φ ρ x)) := by
  have hz : ContDiff ℝ ∞ (fun q : ℝ × Plane => q.2.1) := contDiff_fst.comp contDiff_snd
  have ht : ContDiff ℝ ∞ (fun q : ℝ × Plane => q.2.2) := contDiff_snd.comp contDiff_snd
  exact (((hz.sub ((h.smoothA.comp hz).mul ht)).sub
    (((h.smoothC.comp hz).mul contDiff_const).mul contDiff_fst)).add
    (h.smoothF.comp (ht.prodMk contDiff_fst))).sub (contDiff_const.mul ht)

theorem slice_diff (h : Model μ ρ α γ φ) (x w : ℝ) :
    Differentiable ℝ (physical α γ φ ρ x w) :=
  ((h.physical_smooth x).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)

theorem value_smooth (h : Model μ ρ α γ φ) (x : ℝ) : ContDiff ℝ ∞ (h.phaseValue x) :=
  (h.physical_smooth x).comp (contDiff_id.prodMk (h.center_smooth x))

theorem residual_smooth (h : Model μ ρ α γ φ) (x : ℝ) : SmoothFamily (h.residual x) :=
  (Complex.ofRealCLM.contDiff.comp
    ((h.physical_smooth x).sub ((h.value_smooth x).comp contDiff_fst))).mul contDiff_const

theorem first_grad (h : Model μ ρ α γ φ) (x w z t : ℝ) :
    grad (physical α γ φ ρ x w) true (z,t) = 1-deriv α z*t-deriv γ z*ρ^2*w := by
  have hd := (h.slice_diff x w (z,t)).hasFDerivAt.comp_hasDerivAt z
    (HasDerivAt.prodMk (hasDerivAt_id' z) (hasDerivAt_const z t))
  have ha := (h.smoothA.differentiable (by simp) z).hasDerivAt
  have hc := (h.smoothC.differentiable (by simp) z).hasDerivAt
  exact hd.unique (((((hasDerivAt_id' z).sub (ha.mul_const t)).sub
    ((hc.mul_const (ρ^2)).mul_const w)).add_const (φ t w)).sub_const (x*t))

theorem second_grad (h : Model μ ρ α γ φ) (x w z t : ℝ) :
    grad (physical α γ φ ρ x w) false (z,t) = -α z+du φ t w-x := by
  have hd := (h.slice_diff x w (z,t)).hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_const t z) (hasDerivAt_id' t))
  have hi := hasDerivAt_id' t
  have ht := ((((hi.const_mul (α z)).const_sub z).sub_const (γ z*ρ^2*w)).add
    (h.smoothF.slice t w).1).sub (hi.const_mul x)
  simp only [mul_one] at ht
  exact hd.unique ht

theorem critical (h : Model μ ρ α γ φ) (x w : ℝ) (i : Bool) :
    grad (physical α γ φ ρ x w) i (h.center x w) = 0 := by
  cases i
  · rw [center,point,h.second_grad _ _ _ _,(h.solves w).2.1 x,sub_self]
  · rw [center,point,h.first_grad _ _ _ _]
    exact (h.solves w).1 x

theorem residual_vanishes (h : Model μ ρ α γ φ) (x : ℝ) :
    vanishes (h.center x) (h.residual x) := by
  refine ⟨fun w => ?_,fun i w => ?_⟩
  · simp [residual,exponent,phaseValue,value,center,physical]
  · let z := h.center x w
    have hf := (h.slice_diff x w z).hasFDerivAt.sub_const (h.phaseValue x w)
    have he := (Complex.ofRealCLM.hasFDerivAt.comp z hf).mul_const Complex.I
    have eq : fderiv ℝ (h.residual x w) z = _ := he.fderiv
    change fderiv ℝ (h.residual x w) z (axis i) = 0
    rw [eq]
    have hv : fderiv ℝ (physical α γ φ ρ x w) z (axis i) = 0 := h.critical x w i
    simp [hv]

end Model
end Flandrin.OpposingTemporal.Stationary
