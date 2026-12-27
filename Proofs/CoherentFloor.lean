module
public import CoherentRemainder

@[expose] public section

/-! Explicit choice of Taylor order in the coherent-column estimate for bp:localization. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Wigner.Fock Wigner.Strip.Interior
open scoped ComplexConjugate SchwartzMap

variable {h d M : ℝ} (hh : 0 < h)

include hh in
/-- The manuscript's integer order absorbs both the moment and the linear prefactor. -/
theorem coherent_floor_estimate (hd : 0 < d) (hs : h ≤ d^2 / 64) (hM : 0 ≤ M) :
    let l := ⌊d^2 / (64*h)⌋₊
    1 ≤ l ∧ 2*M*((l:ℝ)+1) * (2 * √(h*l)/d)^l ≤ 2*M*exp (-(d^2/(256*h))) := by
  intro l
  have hl : 1 ≤ l := Nat.floor_pos.mpr ((le_div_iff₀ (by positivity)).mpr (by linarith))
  have hlow : 1 ≤ (l : ℝ) := by exact_mod_cast hl
  have hhi : (l : ℝ) ≤ d^2/(64*h) := Nat.floor_le (by positivity)
  have hbase : 2 * √(h*l)/d ≤ 1/4 := by
    have hu : √(h*l) ≤ d/8 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hv := (le_div_iff₀ (by positivity : 0 < 64*h)).mp hhi
      nlinarith
    exact (div_le_iff₀ hd).mpr (by linarith)
  have hlin : (l : ℝ)+1 ≤ 2^l := by
    exact_mod_cast (show l+1 ≤ 2^l from Nat.lt_two_pow_self)
  have ht : d^2/(64*h) < (l:ℝ)+1 := Nat.lt_floor_add_one _
  have hexp : (l:ℝ) * (-1/2) ≤ -(d^2/(256*h)) := by
    rw [show d^2/(256*h) = (d^2/(64*h))/4 by ring]
    linarith
  refine ⟨hl, ?_⟩
  rw [mul_assoc (2*M)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ 2^l * (1/4:ℝ)^l :=
      mul_le_mul hlin (pow_le_pow_left₀ (by positivity) hbase l) (by positivity) (by positivity)
    _ = (1/2:ℝ)^l := by rw [← mul_pow, show (2:ℝ) * (1/4) = 1/2 by norm_num]
    _ ≤ exp (-1/2)^l :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-1/2)]) _
    _ ≤ _ := by rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.mpr hexp

variable {j : ℝ × ℝ → ℝ} (hj : Measurable j) (hb : ∀ p, |j p| ≤ M)

/-- Exponential column bound from the global Taylor error and weak polynomial
cancellation, using the physical Gaussian quadrature and an integer Taylor order. -/
theorem ovalCorrection_column_exp_of_cancel (z : ℂ)
    (hd : 0 < d) (hs : h ≤ d^2 / 64) {P : ℕ → ℝ × ℝ → ℂ}
    (hP : ∀ l : ℕ, 1 ≤ l → ∀ t, Measurable (fun x => P l (t,x)))
    (hrem : ∀ l : ℕ, 1 ≤ l → ∀ t x,
      ‖(j (t,x) : ℂ) - P l (t,x)‖ ≤ 2*M*((l:ℝ)+1)*(2*|x-lineProjection t z|/d)^l)
    (hcancel : ∀ l : ℕ, 1 ≤ l → ∀ g : 𝓢(ℝ, ℂ),
      let F := fun t => ∫ x, P l (t,x) * (oscillatorRotation hh t (coherentState hh z) x *
        conj (oscillatorRotation hh t (g.toLp 2) x))
      IntegrableOn F (Ioo (-π) π) ∧ (∫ t in Ioo (-π) π, F t) = 0) :
    ‖ovalCorrection hh hj hb (coherentState hh z)‖ ≤ 2*M*exp (-(d^2/(256*h))) := by
  let l := ⌊d^2 / (64*h)⌋₊
  have hM := (abs_nonneg _).trans (hb (0,0))
  obtain ⟨hl,hfloor⟩ := coherent_floor_estimate hh hd hs hM
  let A := 2*M*((l:ℝ)+1)*(2/d)^l
  have hA : 0 ≤ A := by unfold A; positivity
  have hr (t x : ℝ) : ‖(j (t,x):ℂ) - P l (t,x)‖ ≤ A * |x-lineProjection t z|^l := by
    refine (hrem l hl t x).trans_eq ?_
    unfold A
    rw [mul_assoc (2*M*((l:ℝ)+1)) ((2/d)^l), ← mul_pow, div_mul_eq_mul_div]
  refine (ovalCorrection_column_le_of_cancel hh hj hb z (P l) (hP l hl) hA hr
    (hcancel l hl)).trans ?_
  unfold A
  rw [mul_assoc (2*M*((l:ℝ)+1)) ((2/d)^l), ← mul_pow, div_mul_eq_mul_div]
  exact hfloor

#print axioms coherent_floor_estimate
#print axioms ovalCorrection_column_exp_of_cancel
end Wigner.Oval
