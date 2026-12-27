module
public import WignerSupplementPureBigradedBracketWordsDot
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Formal coefficient algebra for the radial logarithmic derivative
of a symmetric product Y(y) X(x) Y(y). The adjoint ODE is expressed
as its exact coefficient identity. We derive weighted bracket
control without invoking the full Baker–Campbell–Hausdorff series.
The later analytic extraction of the coefficient identity from a
general Lie-group curve is intentionally separate. -/
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- L(t)=t Z(t)⁻¹ Z'(t) and A(t)=Ad(Z(t)⁻¹). The identity is
the coefficient of t A'(t)=-ad(L(t))∘A(t), with no factorial
normalization missing: L_n and A_n are ordinary power-series
coefficients. -/
structure FormalRadialAdjointDot (B : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (L : ℕ → E) (A : ℕ → E →ₗ[ℝ] E) : Prop where
  body_zero : L 0 = 0
  adjoint_zero : ∀ v, A 0 v = v
  ode : ∀ n : ℕ, ∀ v : E,
    (n:ℝ) • A n v = -(∑ k ∈ range (n+1), B (L k) (A (n-k) v))

theorem FormalRadialAdjointDot.recurrence {B : E →ₗ[ℝ] E →ₗ[ℝ] E}
    {L : ℕ → E} {A : ℕ → E →ₗ[ℝ] E}
    (h : FormalRadialAdjointDot B L A) (n : ℕ) (hn : 0 < n) (v : E) :
    A n v = (n:ℝ)⁻¹ • (-(∑ k ∈ range n, B (L (k+1)) (A (n-(k+1)) v))) := by
  have he := h.ode n v
  rw [Finset.sum_range_succ',h.body_zero,map_zero,LinearMap.zero_apply,add_zero] at he
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  calc
    A n v = (n:ℝ)⁻¹ • ((n:ℝ) • A n v) := by
      rw [smul_smul,inv_mul_cancel₀ hn',one_smul]
    _ = _ := by rw [he]

/-- Exactly the coefficient of the actual symmetric-product radial
body formula A_Y A_X L_Y + A_Y L_X + L_Y. -/
def symmetricRadialBodyCoeffDot (LX LY : ℕ → E)
    (AX AY : ℕ → E →ₗ[ℝ] E) (i j : ℕ) : E :=
  (∑ k ∈ range (j+1), AY k (AX i (LY (j-k)))) + AY j (LX i) +
    (if i = 0 then LY j else 0)

theorem symmetricRadialBody_first_dot {B : E →ₗ[ℝ] E →ₗ[ℝ] E}
    {LX LY : ℕ → E} {AX AY : ℕ → E →ₗ[ℝ] E}
    (hX : FormalRadialAdjointDot B LX AX) (hY : FormalRadialAdjointDot B LY AY)
    (i : ℕ) : symmetricRadialBodyCoeffDot LX LY AX AY i 0 = LX i := by
  have _ := hX
  simp [symmetricRadialBodyCoeffDot,hY.body_zero,hY.adjoint_zero]

theorem symmetricRadialBody_second_succ_dot {B : E →ₗ[ℝ] E →ₗ[ℝ] E}
    {LX LY : ℕ → E} {AX AY : ℕ → E →ₗ[ℝ] E}
    (hX : FormalRadialAdjointDot B LX AX) (hY : FormalRadialAdjointDot B LY AY)
    (n : ℕ) :
    symmetricRadialBodyCoeffDot LX LY AX AY 0 (n+1) =
      (2:ℝ) • LY (n+1) + ∑ k ∈ range n, AY (k+1) (LY (n-k)) := by
  unfold symmetricRadialBodyCoeffDot
  simp only [hX.adjoint_zero,hX.body_zero,map_zero,add_zero]
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self,hY.body_zero,map_zero,add_zero]
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero,Nat.add_sub_add_right,hY.adjoint_zero,two_smul]
  simp only [ite_true,add_assoc,add_comm]

/-- A single ordinary coefficient family for the first coordinate
preserves exact weighted grades under its adjoint series. -/
theorem adjoint_first_grade_dot (B : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (LX : ℕ → E) (AX : ℕ → E →ₗ[ℝ] E) (hX : FormalRadialAdjointDot B LX AX)
    (Grade : ℕ × ℕ → Submodule ℝ E)
    (hpure : ∀ n : ℕ, 0 < n → LX n ∈ Grade (n,0))
    (hbr : ∀ i j k l : ℕ, ∀ v w : E, v ∈ Grade (i,j) → w ∈ Grade (k,l) →
      B v w ∈ Grade (i+k,j+l)) :
    ∀ n i j : ℕ, ∀ v : E, v ∈ Grade (i,j) → AX n v ∈ Grade (i+n,j) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i j v hv
    by_cases hn : n = 0
    · subst n
      simpa only [hX.adjoint_zero,Nat.add_zero] using hv
    · have hn' : 0 < n := Nat.pos_of_ne_zero hn
      have hs : (∑ k ∈ range n, B (LX (k+1)) (AX (n-(k+1)) v)) ∈ Grade (i+n,j) := by
        apply Submodule.sum_mem
        intro k hk
        have hk' := Finset.mem_range.mp hk
        have h₁ := hpure (k+1) (by omega)
        have h₂ := ih (n-(k+1)) (by omega) i j v hv
        have h := hbr (k+1) 0 (i+(n-(k+1))) j _ _ h₁ h₂
        have he : k+1+(i+(n-(k+1))) = i+n := by omega
        simpa only [he,zero_add] using h
      rw [hX.recurrence n hn']
      exact (Grade (i+n,j)).smul_mem _ ((Grade (i+n,j)).neg_mem hs)

/-- Recover the coefficients of the half-curve's radial derivative
from the ACTUAL second-axis product Y², simultaneously with the
degree action of its adjoint coefficients. This is the step that
would otherwise require unpacking the BCH series. -/
theorem adjoint_second_grade_dot (B : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (LX LY : ℕ → E) (AX AY : ℕ → E →ₗ[ℝ] E)
    (hX : FormalRadialAdjointDot B LX AX) (hY : FormalRadialAdjointDot B LY AY)
    (Grade : ℕ × ℕ → Submodule ℝ E)
    (hpure : ∀ n : ℕ, 0 < n → symmetricRadialBodyCoeffDot LX LY AX AY 0 n ∈ Grade (0,n))
    (hbr : ∀ i j k l : ℕ, ∀ v w : E, v ∈ Grade (i,j) → w ∈ Grade (k,l) →
      B v w ∈ Grade (i+k,j+l)) :
    ∀ n : ℕ, LY n ∈ Grade (0,n) ∧
      ∀ i j : ℕ, ∀ v : E, v ∈ Grade (i,j) → AY n v ∈ Grade (i,j+n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨?_,?_⟩
      · rw [hY.body_zero]
        exact (Grade (0,0)).zero_mem
      · intro i j v hv
        simpa only [hY.adjoint_zero,Nat.add_zero] using hv
    | succ m =>
      have hsum : (∑ k ∈ range m, AY (k+1) (LY (m-k))) ∈ Grade (0,m+1) := by
        apply Submodule.sum_mem
        intro k hk
        have hk' := Finset.mem_range.mp hk
        have h₁ := (ih (m-k) (by omega)).1
        have h₂ := (ih (k+1) (by omega)).2 0 (m-k) (LY (m-k)) h₁
        have he : m-k+(k+1) = m+1 := by omega
        simpa only [he] using h₂
      have hPure := hpure (m+1) (by omega)
      have hEq : LY (m+1) = (1/2:ℝ) •
          (symmetricRadialBodyCoeffDot LX LY AX AY 0 (m+1) -
            ∑ k ∈ range m, AY (k+1) (LY (m-k))) := by
        rw [symmetricRadialBody_second_succ_dot hX hY m,add_sub_cancel_right,smul_smul]
        norm_num
      have hL : LY (m+1) ∈ Grade (0,m+1) := by
        rw [hEq]
        exact (Grade (0,m+1)).smul_mem _ ((Grade (0,m+1)).sub_mem hPure hsum)
      refine ⟨hL,?_⟩
      intro i j v hv
      have hs : (∑ k ∈ range (m+1), B (LY (k+1)) (AY (m+1-(k+1)) v)) ∈ Grade (i,j+(m+1)) := by
        apply Submodule.sum_mem
        intro k hk
        have hk' := Finset.mem_range.mp hk
        have h₁ : LY (k+1) ∈ Grade (0,k+1) := by
          by_cases he : k+1 = m+1
          · simpa only [he] using hL
          · exact (ih (k+1) (by omega)).1
        have h₂ := (ih (m+1-(k+1)) (by omega)).2 i j v hv
        have h := hbr 0 (k+1) i (j+(m+1-(k+1))) _ _ h₁ h₂
        have he : k+1+(j+(m+1-(k+1))) = j+(m+1) := by omega
        simpa only [zero_add,he] using h
      rw [hY.recurrence (m+1) (by omega)]
      exact (Grade (i,j+(m+1))).smul_mem _ ((Grade (i,j+(m+1))).neg_mem hs)

/-- Every coefficient, including all mixed bidegrees, lies in the
span of actual pure radial-body coefficients and their brackets
of precisely that bidegree. No nondegenerate determinant, no
assumption of nilpotency, and no mixed-field control is assumed. -/
theorem symmetricRadialBody_pure_bracket_control_dot
    (B : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (LX LY : ℕ → E) (AX AY : ℕ → E →ₗ[ℝ] E)
    (hX : FormalRadialAdjointDot B LX AX) (hY : FormalRadialAdjointDot B LY AY)
    (i j : ℕ) :
    let W := symmetricRadialBodyCoeffDot LX LY AX AY
    W i j ∈ pureBracketGradeDot B (fun n => W n 0) (fun n => W 0 n) (i,j) := by
  let W := symmetricRadialBodyCoeffDot LX LY AX AY
  let Y := fun n : ℕ => W 0 n
  let Grade := pureBracketGradeDot B LX Y
  have hbr : ∀ i j k l : ℕ, ∀ v w : E, v ∈ Grade (i,j) → w ∈ Grade (k,l) →
      B v w ∈ Grade (i+k,j+l) :=
    pureBracketGrade_bracket_dot B LX Y
  have hXpure : ∀ n : ℕ, 0 < n → LX n ∈ Grade (n,0) :=
    pureBracketGrade_first_dot B LX Y
  have hYpure : ∀ n : ℕ, 0 < n → W 0 n ∈ Grade (0,n) :=
    pureBracketGrade_second_dot B LX Y
  have hAX := adjoint_first_grade_dot B LX AX hX Grade hXpure hbr
  have hAY := adjoint_second_grade_dot B LX LY AX AY hX hY Grade hYpure hbr
  have hx : LX i ∈ Grade (i,0) := by
    by_cases hi : i = 0
    · subst i
      rw [hX.body_zero]
      exact (Grade (0,0)).zero_mem
    · exact hXpure i (Nat.pos_of_ne_zero hi)
  have hW : W i j ∈ Grade (i,j) := by
    unfold W symmetricRadialBodyCoeffDot
    apply (Grade (i,j)).add_mem
    · apply (Grade (i,j)).add_mem
      · apply Submodule.sum_mem
        intro k hk
        have hk' := Finset.mem_range.mp hk
        have h₁ := (hAY (j-k)).1
        have h₂ := hAX i 0 (j-k) (LY (j-k)) h₁
        have h₃ := (hAY k).2 (0+i) (j-k) (AX i (LY (j-k))) h₂
        have he : j-k+k = j := by omega
        simpa only [zero_add,he] using h₃
      · simpa only [zero_add] using (hAY j).2 i 0 (LX i) hx
    · split
      · rename_i hi
        subst i
        exact (hAY j).1
      · exact (Grade (i,j)).zero_mem
  have hFirst : (fun n => W n 0) = LX :=
    funext fun n => symmetricRadialBody_first_dot hX hY n
  change W i j ∈ pureBracketGradeDot B (fun n => W n 0) Y (i,j)
  rw [hFirst]
  exact hW

#print axioms FormalRadialAdjointDot.recurrence
#print axioms symmetricRadialBody_first_dot
#print axioms symmetricRadialBody_second_succ_dot
#print axioms adjoint_first_grade_dot
#print axioms adjoint_second_grade_dot
#print axioms symmetricRadialBody_pure_bracket_control_dot
end Wigner.SupplementPV.AnalyticWordControlDot
