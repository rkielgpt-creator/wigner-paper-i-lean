module
public import OpposingTemporalOrdinary

@[expose] public section

/-!
Transport commutes with subtraction of the value at the center. This
avoids imposing bounds on derivatives of the critical value when estimating
the residual phase. Only the ordinary derivatives of the original phase
including the Fourier term are used.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open scoped ContDiff Interval

def subtractCenter (y : ℝ → Plane) (F : Family) : Family :=
  fun w z => F w z - F w (y w)

variable {S : Set Plane} {C p Y w : ℝ} {n : ℕ} {F : Family} {y : ℝ → Plane}

theorem subtractCenter.smooth (hf : SmoothFamily F) (hy : ContDiff ℝ ∞ y) :
    SmoothFamily (subtractCenter y F) :=
  hf.sub ((hf.comp (contDiff_id.prodMk hy)).comp contDiff_fst)

theorem travel.subtract (hf : SmoothFamily F) (hy : ContDiff ℝ ∞ y) :
    travel y (subtractCenter y F) = subtractCenter y (travel y F) := by
  funext w z
  let p := z-y w
  have he : y w+p=z := add_sub_cancel _ _
  have hc := travel.deriv (subtractCenter.smooth hf hy) hy w p
  have hd := travel.deriv hf hy w p
  have h₀ := travel.deriv hf hy w 0
  simp only [add_zero] at h₀
  have eq := hc.unique (hd.fun_sub h₀)
  rw [he] at eq
  exact eq

theorem Jet.subtract_value {f : Scalar} {z : Plane} (hf : Jet S p n C f)
    (hp : 0 ≤ p) (hC : 0 ≤ C) (hz : z ∈ S) :
    Jet S p n (2*C) (fun q => f q - f z) := by
  induction n with
  | zero =>
    refine zero_iff.mpr ⟨hf.cont.sub continuous_const,fun q hq => ?_⟩
    exact (norm_sub_le _ _).trans
      ((add_le_add (hf.point hq) (hf.point hz)).trans (le_of_eq (by ring)))
  | succ n ih =>
    refine succ_iff.mpr ⟨ih hf.restrict,hf.diff.sub_const _,fun i => ?_⟩
    rw [show dir i (fun q => f q-f z) = dir i f by funext t; simp [dir, ((hf.diff t).hasFDerivAt.sub_const (f z)).fderiv] ]
    exact (hf.derivative i).increase hp Subset.rfl
      (mul_le_mul_of_nonneg_right (by linarith) hp)

theorem Ordinary.residual (hf : SmoothFamily F) (hy : ContDiff ℝ ∞ y)
    (hC : 0 ≤ C) (hY : 1 ≤ Y) (hv : speed Y y w) (hz : y w ∈ S)
    (h : Ordinary S 1 w n C F) :
    Jet S 1 n (4*Y^2*C) (travel y (subtractCenter y F) w) ∧
    Jet S 1 n (4*Y^2*C) (travel y (travel y (subtractCenter y F)) w) := by
  obtain ⟨_,h₁,h₂⟩ := h.jets hf hy hC le_rfl hY hv
  rw [travel.subtract hf hy,travel.subtract (travel.smooth hf hy) hy]
  have hu := h₁.subtract_value zero_le_one (by positivity) hz
  have hv' := h₂.subtract_value zero_le_one (by positivity) hz
  rw [show 2*(2*Y^2*C*1) = 4*Y^2*C by ring] at hu
  rw [show 2*(2*Y^2*C*1^2) = 4*Y^2*C by ring] at hv'
  exact ⟨hu,hv'⟩

variable {μ ρ : ℝ} {α γ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}

def rawPhase (α γ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (ρ x : ℝ) : Family :=
  fun w z => (physical α γ φ ρ x w z:ℂ) * Complex.I

theorem Model.raw_smooth (h : Model μ ρ α γ φ) (x : ℝ) :
    SmoothFamily (rawPhase α γ φ ρ x) :=
  (Complex.ofRealCLM.contDiff.comp (h.physical_smooth x)).mul contDiff_const

theorem Model.residual_eq (h : Model μ ρ α γ φ) (x : ℝ) :
    h.residual x = subtractCenter (h.center x) (rawPhase α γ φ ρ x) := by
  funext w z
  simp only [residual,exponent,phaseValue,value,subtractCenter,center,rawPhase,physical,
    Complex.ofReal_sub,sub_mul]

end Flandrin.OpposingTemporal.Stationary
