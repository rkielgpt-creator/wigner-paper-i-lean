module
public import OpposingTemporalLocalConclusion

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Local
open MeasureTheory Real Set Filter
open scoped ContDiff Interval Topology

variable {a b c d z₀ z₁ r μ A ε η T : ℝ} {ι : Type}
  {q : Setup a b c d z₀ z₁ r μ A} {ρ : ι → ℝ} {α γ : ι → ℝ → ℝ} {φ : ι → ℝ → ℝ → ℝ}

/-- The two smallness conditions can use the same positive threshold
with the roles of the curvature and phase interchanged. -/
def Setup.threshold (q : Setup a b c d z₀ z₁ r μ A) (u : ℝ) :=
  μ^2/2 / (1+q.M u*q.cost)

theorem Setup.threshold_pos (q : Setup a b c d z₀ z₁ r μ A) {u : ℝ} (hu : 0 ≤ u) :
    0 < q.threshold u := by
  have := q.lower
  have := q.M_nn hu
  have := q.cost_one
  unfold Setup.threshold
  positivity

theorem Setup.threshold_test (q : Setup a b c d z₀ z₁ r μ A) {u : ℝ} (hu : 0 ≤ u) :
    q.M u*(q.cost*q.threshold u) ≤ μ^2/2 := by
  have := q.M_nn hu
  have := q.cost_one
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (q.threshold_pos hu).le).trans_eq ?_
  exact mul_div_cancel₀ _ (by positivity)

theorem Setup.threshold_swap (q : Setup a b c d z₀ z₁ r μ A) {u : ℝ} (hu : 0 ≤ u) :
    q.M (q.threshold u)*(q.cost*u) ≤ μ^2/2 := by
  rw [show q.M (q.threshold u)*(q.cost*u) = q.M u*(q.cost*q.threshold u) by
    unfold Setup.M
    ring]
  exact q.threshold_test hu

/-- Fixed data for the two time coefficients, independent of any phase or
curvature threshold. Only three low-order bounds need the displayed A. -/
structure TimeData (q : Setup a b c d z₀ z₁ r μ A) (ρ : ι → ℝ)
    (α γ : ι → ℝ → ℝ) : Prop where
  alpha : Control (collar z₀ z₁ r) α
  gamma : Control (collar z₀ z₁ r) γ
  pos : ∀ i, 0 < ρ i
  le : ∀ i, ρ i ≤ 1
  slopeA : ∀ i, ∀ z ∈ collar z₀ z₁ r, μ ≤ deriv (α i) z
  slopeC : ∀ i, ∀ z ∈ collar z₀ z₁ r, μ ≤ deriv (γ i) z
  valueA : ∀ i, ∀ z ∈ collar z₀ z₁ r, |α i z| ≤ A
  boundC : ∀ i, ∀ z ∈ collar z₀ z₁ r, |deriv (γ i) z| ≤ A
  curveC : ∀ i, ∀ z ∈ collar z₀ z₁ r, |deriv (deriv (γ i)) z| ≤ A

def Curve (z₀ z₁ r : ℝ) (ρ : ι → ℝ) (α : ι → ℝ → ℝ) (η : ℝ) :=
  ∀ i, ∀ z ∈ collar z₀ z₁ r, |deriv (deriv (α i)) z| + ρ i^2 ≤ η

def SmallField (a b c d r : ℝ) (φ : ι → ℝ → ℝ → ℝ) (ε : ℝ) :=
  Control (fieldBox a b c d r) (fun i => Function.uncurry (φ i)) ∧
    ∀ i, JetTwo (fieldBox a b c d r) (Function.uncurry (φ i)) ε

theorem TimeData.rough (h : TimeData q ρ α γ) (he : 0 ≤ η) (hc : Curve z₀ z₁ r ρ α η)
    (hf : SmallField a b c d r φ (q.threshold η)) :
    Data q ρ α γ φ (q.threshold η) η :=
  ⟨h.alpha,h.gamma,hf.1,h.pos,h.le,h.slopeA,h.slopeC,h.valueA,h.boundC,h.curveC,
    hc,hf.2,(q.threshold_pos he).le,he,q.threshold_test he⟩

def normalize (ρ : ι → ℝ) (φ : ι → ℝ → ℝ → ℝ) (i : ι) (t w : ℝ) :=
  φ i t w / ρ i^2

theorem TimeData.scale (h : TimeData q ρ α γ) (hT : 0 ≤ T)
    (hf : SmallField a b c d r (normalize ρ φ) T) :
    Scaled q ρ φ (q.threshold T) T := by
  refine ⟨hf.1,?_,hT,q.threshold_swap hT⟩
  intro i n hn x hx
  have he : Function.uncurry (φ i) = ρ i^2 • Function.uncurry (normalize ρ φ i) := by
    funext p
    exact (mul_div_cancel₀ _ (pow_ne_zero 2 (h.pos i).ne')).symm
  rw [he,iteratedFDeriv_const_smul_apply ((hf.1.smooth i x hx).of_le (by simp)),norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_comm T]
  exact mul_le_mul_of_nonneg_left (hf.2 i n hn x hx) (sq_nonneg _)

theorem TimeData.scaled (h : TimeData q ρ α γ) (hT : 0 ≤ T)
    (hc : Curve z₀ z₁ r ρ α (q.threshold T))
    (hf : SmallField a b c d r (normalize ρ φ) T) :
    Data q ρ α γ φ T (q.threshold T) := by
  have g := h.scale hT hf
  refine ⟨h.alpha,h.gamma,?_,h.pos,h.le,h.slopeA,h.slopeC,h.valueA,h.boundC,h.curveC,
    hc,?_,hT,(q.threshold_pos hT).le,g.small⟩
  · have hρ := Control.const (fieldBox a b c d r) (u:=fun i => ρ i^2)
      zero_le_one (fun i => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (h.pos i).le (h.le i))
    have he : (fun i => Function.uncurry (φ i)) =
        fun i (x : Plane) => ρ i^2 * (φ i x.1 x.2 / ρ i^2) := by
      funext i x
      exact (mul_div_cancel₀ _ (pow_ne_zero 2 (h.pos i).ne')).symm
    rw [he]
    exact hρ.mul g.normalized
  · intro i n hn x hx
    exact (g.phase i n hn x hx).trans
      (mul_le_of_le_one_right hT (pow_le_one₀ (h.pos i).le (h.le i)))

end Flandrin.OpposingTemporal.Stationary.Local
