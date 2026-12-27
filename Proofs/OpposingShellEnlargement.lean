module
public import OpposingShellScaled

@[expose] public section

noncomputable section
namespace Flandrin.OpposingShell
open Real Finset
open scoped ComplexConjugate InnerProductSpace
variable {ι κ τ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory ContinuousLinearMap
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable {R k M : ℝ} {w : ℕ}

open FourierTransform SchwartzMap
open scoped ContDiff

variable {P F : ℤ → Symbol X} {φ : 𝓢(X,ℂ)} {a b : ℝ}

structure Band (P : ℤ → Symbol X) (M a b : ℝ) : Prop where
  lower : 0 < a
  small : a ≤ 1
  upper : 1 ≤ b
  shell : ∀ q x, (P q).value x ≠ 0 →
    a*radius M q ≤ ‖x‖ ∧ ‖x‖ ≤ b*radius M q

def region (a b M : ℝ) (q : ℤ) : Set X :=
  {x | ‖x‖ ∈ Set.Icc (a/2 * radius M q) (2*b * radius M q)}

def enlargedSymbol (a b M : ℝ) (q : ℤ) : Symbol X where
  value := (region a b M q).indicator (fun _ => 1)
  measurable :=
    measurable_const.indicator (measurableSet_Icc.preimage measurable_norm)
  bound x := by
    by_cases hx : x ∈ region a b M q <;> simp [hx]

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
theorem Band.enlarged (h : Band P M a b) :
    Enlarged P (enlargedSymbol a b M) M a b := by
  refine ⟨h.lower,h.small,h.upper,h.shell,?_⟩
  intro q x h₁ h₂
  exact Set.indicator_of_mem (show x ∈ region a b M q from ⟨h₁,h₂⟩) (fun _ : X => (1:ℂ))

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
theorem enlarged_shells (hM : 0 < M) (ha : 0 < a)
    (hw : (2*b)^2 ≤ (a/2)^2 * 2^w) :
    Shells (enlargedSymbol a b M : ℤ → Symbol X)
      (fun x => ‖x‖^2) ((a/2)^2 * M) 2 w := by
  intro q x hx
  have hm : x ∈ region a b M q := by
    by_contra hn
    exact hx (Set.indicator_of_notMem hn (fun _ : X => (1:ℂ)))
  have hr := radius_pos hM q
  change a/2*radius M q ≤ ‖x‖ ∧ ‖x‖ ≤ 2*b*radius M q at hm
  obtain ⟨hl,hu⟩ := hm
  constructor
  · have he := pow_le_pow_left₀ (by positivity) hl 2
    rw [mul_pow,radius_sq hM,dyadic,← mul_assoc] at he
    exact he
  · calc
      _ ≤ (2*b*radius M q)^2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
      _ = (2*b)^2 * (M*dyadic q) := by rw [mul_pow,radius_sq hM]
      _ ≤ ((a/2)^2 * 2^w) * (M*dyadic q) :=
        mul_le_mul_of_nonneg_right hw (mul_pos hM (dyadic_pos q)).le
      _ = _ := by unfold dyadic; ring

theorem enlarged_analysis (hM : 0 < M) (ha : 0 < a)
    (hw : (2*b)^2 ≤ (a/2)^2 * 2^w) :
    Bessel (fun q => posOp (enlargedSymbol (X:=X) a b M q)) (overlapFactor w) :=
  ((enlarged_shells (X:=X) hM ha hw).overlap (by positivity) (by norm_num)).analysis
    (LinearIsometryEquiv.refl ℂ (Data X))

end Flandrin.OpposingShell
