module
public import OpposingShellAnnuli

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

theorem decay_eq {i q : ℤ} (h : i ≤ q) : decay (i-q) = dyadic (i-q) := by
  have he := congrArg dyadic (show i-q = -((i-q).natAbs : ℤ) by omega)
  rw [he]
  unfold decay dyadic
  rw [zpow_neg,zpow_natCast,one_div,inv_pow]

theorem decay_swap (i q : ℤ) : decay (q-i) = decay (i-q) := by
  unfold decay
  rw [show q-i = -(i-q) by omega,Int.natAbs_neg]

theorem radius_mono (hM : 0 < M) : Monotone (radius M) := by
  intro i q hi
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi) hM.le)

def edgeRadius (M : ℝ) (i q : ℤ) := max (radius M i) (radius M q)

theorem edge_pos (hM : 0 < M) (i q : ℤ) : 0 < edgeRadius M i q :=
  lt_of_lt_of_le (radius_pos hM i) (le_max_left _ _)

theorem ratio_eq (hM : 0 < M) (i q : ℤ) :
    radius M i^2 * radius M q^2 = decay (i-q) * edgeRadius M i q^4 := by
  have h {i q : ℤ} (hi : i ≤ q) :
      radius M i^2 * radius M q^2 = decay (i-q) * edgeRadius M i q^4 := by
    rw [radius_ratio hM i q,decay_eq hi,edgeRadius,max_eq_right (radius_mono hM hi)]
    ring
  rcases le_total i q with hi|hi
  · exact h hi
  · rw [mul_comm,h hi,decay_swap i q,edgeRadius,edgeRadius,max_comm]

/-- Position support of P and the enlarged region where P' is one.
All constants are fixed independently of the two indices and M. -/
structure Enlarged (P P' : ℤ → Symbol X) (M a b : ℝ) : Prop where
  lower : 0 < a
  small : a ≤ 1
  upper : 1 ≤ b
  shell : ∀ q x, (P q).value x ≠ 0 →
    a*radius M q ≤ ‖x‖ ∧ ‖x‖ ≤ b*radius M q
  plateau : ∀ q y, a/2*radius M q ≤ ‖y‖ → ‖y‖ ≤ 2*b*radius M q → (P' q).value y = 1

variable {a b : ℝ} {P P' : ℤ → Symbol X}

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X] in
theorem Enlarged.separate (h : Enlarged P P' M a b) (hM : 0 < M)
    {q i : ℤ} {x y : X} (hx : (P q).value x ≠ 0) (hy : (P' q).value y ≠ 1)
    (hi : y ∈ annulus M i) :
    a/2*edgeRadius M i q ≤ ‖x-y‖ := by
  obtain ⟨h₁,h₂⟩ := h.shell q x hx
  have h₃ := (annulus_bounds hM hi).1
  have hr := radius_pos hM q
  have ha := h.lower
  have hs := h.small
  have hb := h.upper
  have lift (h₁ : a/2*radius M i ≤ ‖x-y‖) (h₂ : a/2*radius M q ≤ ‖x-y‖) :
      a/2*edgeRadius M i q ≤ ‖x-y‖ := by
    unfold edgeRadius
    rcases le_total (radius M i) (radius M q) with hh|hh
    · rw [max_eq_right hh]; exact h₂
    · rw [max_eq_left hh]; exact h₁
  by_cases hlow : a/2*radius M q ≤ ‖y‖
  · have hh : 2*b*radius M q < ‖y‖ :=
      lt_of_not_ge (fun h' => hy (h.plateau q y hlow h'))
    have he : ‖y‖-‖x‖ ≤ ‖x-y‖ := by rw [norm_sub_rev];exact norm_sub_norm_le _ _
    have ha' : a/2*radius M i ≤ ‖y‖/2 :=
      (show a/2*radius M i ≤ radius M i/2 by
        nlinarith [radius_pos hM i]).trans (by linarith)
    have hb' : a/2*radius M q ≤ ‖y‖/2 := by
      nlinarith [mul_le_mul_of_nonneg_right hs hr.le,mul_le_mul_of_nonneg_right hb hr.le]
    exact lift (ha'.trans (by linarith)) (hb'.trans (by linarith))
  · have he := norm_sub_norm_le x y
    have hy' := lt_of_not_ge hlow
    have ha' : a/2*radius M i ≤ ‖y‖ :=
      (mul_le_of_le_one_left (radius_pos hM i).le (by linarith)).trans h₃
    exact lift (by linarith) (by linarith)

end Flandrin.OpposingShell
