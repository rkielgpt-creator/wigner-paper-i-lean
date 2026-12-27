module
public import OpposingTemporalLocalPlane
public import OpposingTemporalLocalIntegrate

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Local
open MeasureTheory Real Set Filter
open scoped ContDiff Interval Topology

/-- The rectangle has margin r, lower slope μ and fixed bound A. -/
structure Setup (a b c d z₀ z₁ r μ A : ℝ) : Prop where
  input : a ≤ b
  output : c ≤ d
  time : z₀ ≤ z₁
  margin : 0 < r
  lower : 0 < μ
  one : 1 ≤ A

variable {a b c d z₀ z₁ r μ A ε η T : ℝ} {ι : Type}
  {q : Setup a b c d z₀ z₁ r μ A} {ρ : ι → ℝ} {α γ : ι → ℝ → ℝ} {φ : ι → ℝ → ℝ → ℝ}

namespace Setup

variable (s : Setup a b c d z₀ z₁ r μ A)
def timeMap := retraction s.time s.margin
def planeMap := mask s.input s.output s.margin
def cost := s.planeMap.cost
def height := s.timeMap.bound

/- Use one fixed bound for the w interval, enlarged t interval, and γ''. -/
def width (_s : Setup a b c d z₀ z₁ r μ A) := |a|+|b|+r
def extent := max (max (|c|+|d|+r) s.width)
  (max ((1+A*s.width)/μ) (s.height*A))
def M (η : ℝ) := s.height*η*(s.extent+s.extent^2)
def R (ε : ℝ) := 1+2*(A+s.cost*ε)
def shift (ε : ℝ) := (s.R ε+1+A+s.cost*ε)/μ

def timeExt (f : ℝ → ℝ) := extend s.timeMap f
def fieldExt (f : ℝ → ℝ → ℝ) := Function.curry (truncate s.planeMap (Function.uncurry f))

theorem cost_one : 1 ≤ s.cost := s.planeMap.one
theorem height_one : 1 ≤ s.height := s.timeMap.one
theorem width_nn : 0 ≤ s.width := by unfold width; have := s.margin; positivity
theorem extent_nn : 0 ≤ s.extent :=
  s.width_nn.trans ((le_max_right _ _).trans (le_max_left _ _))

theorem M_nn (hη : 0 ≤ η) : 0 ≤ s.M η :=
  mul_nonneg (mul_nonneg (zero_le_one.trans s.height_one) hη)
    (add_nonneg s.extent_nn (sq_nonneg _))

theorem R_one (he : 0 ≤ ε) : 1 ≤ s.R ε :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (add_nonneg (zero_le_one.trans s.one)
    (mul_nonneg (zero_le_one.trans s.cost_one) he)))

theorem shift_nn (he : 0 ≤ ε) : 0 ≤ s.shift ε := by
  unfold shift
  have := s.lower
  have := s.one
  have := s.cost_one
  have := s.R_one he
  positivity

theorem collar_abs {u v x : ℝ} (hx : x ∈ collar u v r) : |x| ≤ |u|+|v|+r := by
  apply abs_le.mpr
  constructor <;> linarith [hx.1,hx.2,le_abs_self v,neg_le_abs u,abs_nonneg u,abs_nonneg v]

theorem input_abs {w : ℝ} (hw : w ∈ [[a,b]]) : |w| ≤ s.width := by
  rw [uIcc_of_le s.input] at hw
  exact collar_abs (collar.inside s.margin hw)

theorem t_abs {t : ℝ} (ht : t ∈ collar c d r) : |t| ≤ s.extent :=
  (collar_abs ht).trans ((le_max_left _ _).trans (le_max_left _ _))

theorem w_abs {w : ℝ} (hw : w ∈ collar a b r) : |w| ≤ s.extent :=
  (collar_abs hw).trans ((le_max_right _ _).trans (le_max_left _ _))

end Setup

/-- All coefficient hypotheses concern only the original open collars.
η bounds the sum |α''|+ρ². At ρ=1 it may simply be the fixed bound plus one. -/
structure Data (q : Setup a b c d z₀ z₁ r μ A) (ρ : ι → ℝ)
    (α γ : ι → ℝ → ℝ) (φ : ι → ℝ → ℝ → ℝ) (ε η : ℝ) : Prop where
  alpha : Control (collar z₀ z₁ r) α
  gamma : Control (collar z₀ z₁ r) γ
  field : Control (fieldBox a b c d r) (fun i => Function.uncurry (φ i))
  pos : ∀ i, 0 < ρ i
  le : ∀ i, ρ i ≤ 1
  slopeA : ∀ i, ∀ z ∈ collar z₀ z₁ r, μ ≤ deriv (α i) z
  slopeC : ∀ i, ∀ z ∈ collar z₀ z₁ r, μ ≤ deriv (γ i) z
  valueA : ∀ i, ∀ z ∈ collar z₀ z₁ r, |α i z| ≤ A
  boundC : ∀ i, ∀ z ∈ collar z₀ z₁ r, |deriv (γ i) z| ≤ A
  curveC : ∀ i, ∀ z ∈ collar z₀ z₁ r, |deriv (deriv (γ i)) z| ≤ A
  curveA : ∀ i, ∀ z ∈ collar z₀ z₁ r, |deriv (deriv (α i)) z| + ρ i^2 ≤ η
  phase : ∀ i, JetTwo (fieldBox a b c d r) (Function.uncurry (φ i)) ε
  phase_nn : 0 ≤ ε
  curve_nn : 0 ≤ η
  small : q.M η*(q.cost*ε) ≤ μ^2/2

/-- Additional hypotheses for the refined estimate. -/
structure Scaled (q : Setup a b c d z₀ z₁ r μ A) (ρ : ι → ℝ)
    (φ : ι → ℝ → ℝ → ℝ) (η T : ℝ) : Prop where
  normalized : Control (fieldBox a b c d r) (fun i x => φ i x.1 x.2 / ρ i^2)
  phase : ∀ i, JetTwo (fieldBox a b c d r) (Function.uncurry (φ i)) (T*ρ i^2)
  nonneg : 0 ≤ T
  small : q.M η*(q.cost*T) ≤ μ^2/2

theorem Data.unit (h : Data q ρ α γ φ ε η) (hu : ∀ i, ρ i = 1) :
    Scaled q ρ φ η ε := by
  refine ⟨?_,?_,h.phase_nn,h.small⟩
  · simp only [hu,one_pow,div_one]
    exact h.field
  · simpa [hu] using h.phase

end Flandrin.OpposingTemporal.Stationary.Local
