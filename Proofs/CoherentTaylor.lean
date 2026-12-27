module
public import CoherentFloor
public import OvalSegmentMean

@[expose] public section

/-! From local Taylor coefficients to global polynomial approximation and growth. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Wigner.Fock Wigner.Strip.Interior
open scoped ComplexConjugate SchwartzMap

variable {d M : ℝ}

/-- Geometric tail on the inner half of the convergence disc. Outside this
half-disc the bounded function and the finite sum are estimated separately. -/
theorem taylor_error_of_hasSum {a : ℕ → ℂ} {v : ℂ} {x : ℝ} (hd : 0 < d)
    (hv : ‖v‖ ≤ M) (hcoeff : ∀ n, ‖a n‖ ≤ M / d^n)
    (hsum : |x| < d → HasSum (fun n => a n * (x:ℂ)^n) v) (l : ℕ) :
    ‖v - ∑ n ∈ Finset.range l, a n * (x:ℂ)^n‖ ≤ 2*M*((l:ℝ)+1)*(2*|x|/d)^l := by
  have hM := (norm_nonneg _).trans hv
  let q := |x| / d
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q ≤ 2*q := by linarith
  have hterm (n : ℕ) : ‖a n * (x:ℂ)^n‖ ≤ M * q^n := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (hcoeff n) (by positivity : 0 ≤ |x|^n)).trans_eq ?_
    unfold q
    rw [div_pow]
    ring
  rw [show 2*|x|/d = 2*q by unfold q; ring]
  rcases le_or_gt q (1/2) with hhalf | hhalf
  · have hx : |x| < d := (div_lt_one hd).mp (by change q < 1; linarith)
    have htail := (hasSum_nat_add_iff' l).mpr (hsum hx)
    have hgeo : HasSum (fun n : ℕ => M * q^l * (1/2:ℝ)^n) (M * q^l * 2) := by
      simpa only [show (1 - 1/2 : ℝ)⁻¹ = 2 by norm_num] using
        (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left (M*q^l)
    refine (htail.norm_le_of_bounded hgeo ?_).trans ?_
    · intro n
      refine (hterm (n+l)).trans ?_
      rw [add_comm n l, pow_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hhalf n) (by positivity)
    · rw [show M * q^l * 2 = 2*M*q^l by ring]
      apply mul_le_mul _ (pow_le_pow_left₀ hq hq' l) (by positivity) (by positivity)
      exact le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) l])
  · have h2q : 1 ≤ 2*q := by linarith
    have hs : ‖∑ n ∈ Finset.range l, a n * (x:ℂ)^n‖ ≤ (l:ℝ) * (M * (2*q)^l) := by
      apply (norm_sum_le _ _).trans
      refine (Finset.sum_le_card_nsmul _ _ (M * (2*q)^l) ?_).trans_eq (by rw [Finset.card_range, nsmul_eq_mul])
      intro n hn
      have hnl := (Finset.mem_range.mp hn).le
      exact (hterm n).trans (mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ hq hq' n).trans (pow_le_pow_right₀ h2q hnl)) hM)
    have hvm := hv.trans (le_mul_of_one_le_right hM (one_le_pow₀ (n := l) h2q))
    refine (norm_sub_le _ _).trans ((add_le_add hvm hs).trans ?_)
    have hp : 0 ≤ M * ((l:ℝ)+1) * (2*q)^l := by positivity
    linarith only [hp]

/-- Polynomial in the normal coordinate, centered at the projected coherent state. -/
def ridgeTaylor (z : ℂ) (a : ℝ → ℕ → ℂ) (l : ℕ) (p : ℝ × ℝ) : ℂ :=
  ∑ n ∈ Finset.range l, a p.1 n * ((p.2 - lineProjection p.1 z : ℝ):ℂ)^n

variable {z : ℂ} {a : ℝ → ℕ → ℂ} {j : ℝ × ℝ → ℝ}

theorem ridgeTaylor_measurable (z : ℂ) (ha : ∀ n, Measurable (fun t => a t n)) (l : ℕ) :
    Measurable (ridgeTaylor z a l) := by
  apply Finset.measurable_sum
  intro n _
  have hc : Continuous (fun p : ℝ × ℝ => ((p.2 - lineProjection p.1 z : ℝ):ℂ)) := by
    unfold lineProjection
    fun_prop
  exact ((ha n).comp measurable_fst).mul (hc.measurable.pow_const n)

theorem ridgeTaylor_error (hd : 0 < d) (hb : ∀ p, |j p| ≤ M)
    (hcoeff : ∀ t n, ‖a t n‖ ≤ M / d^n)
    (hsum : ∀ t x, |x - lineProjection t z| < d →
      HasSum (fun n => a t n * ((x - lineProjection t z : ℝ):ℂ)^n) (j (t,x) : ℂ))
    (l : ℕ) (t x : ℝ) :
    ‖(j (t,x) : ℂ) - ridgeTaylor z a l (t,x)‖ ≤
      2*M*((l:ℝ)+1)*(2*|x-lineProjection t z|/d)^l := by
  exact taylor_error_of_hasSum hd
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hb (t,x)) (hcoeff t) (hsum t x) l

/-- Line growth hypothesis for the unbounded angular ridge cancellation. -/
theorem polynomial_growth_of_remainder {P : ℝ × ℝ → ℂ} {l : ℕ}
    (hd : 0 < d) (hb : ∀ p, |j p| ≤ M)
    (hrem : ∀ t x, ‖(j (t,x) : ℂ) - P (t,x)‖ ≤
      2*M*((l:ℝ)+1)*(2*|x-lineProjection t z|/d)^l) :
    ∃ B : ℝ, ∀ p : ℝ × ℝ, ‖P p‖ ≤ B*(1+p.2^2)^l := by
  have hM := (abs_nonneg _).trans (hb (0,0))
  let C := 2*(1+‖z‖)/d
  refine ⟨M + 2*M*((l:ℝ)+1)*C^l, ?_⟩
  rintro ⟨t,x⟩
  have hp : |lineProjection t z| ≤ ‖z‖ := by
    simpa [Real.dist_eq, dist_zero_right, lineProjection] using dist_lineProjection_le t z 0
  have hsub : |x - lineProjection t z| ≤ (1+‖z‖)*(1+x^2) := by
    refine (abs_sub _ _).trans ?_
    have hu : |x| ≤ 1+x^2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x+1),sq_nonneg (x-1)]
    nlinarith only [hu, hp, mul_nonneg (norm_nonneg z) (sq_nonneg x)]
  have hbase : 2*|x-lineProjection t z|/d ≤ C * (1+x^2) := by
    unfold C
    rw [div_mul_eq_mul_div, mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsub (by norm_num)) hd.le
  refine (norm_le_norm_add_norm_sub (j (t,x) : ℂ) (P (t,x))).trans ?_
  dsimp only
  rw [Complex.norm_real, Real.norm_eq_abs, add_mul, mul_assoc (2*M*((l:ℝ)+1)), ← mul_pow]
  exact add_le_add ((hb (t,x)).trans (le_mul_of_one_le_right hM
    (one_le_pow₀ (by nlinarith)))) ((hrem t x).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase l) (by positivity)))

#print axioms taylor_error_of_hasSum
#print axioms ridgeTaylor_measurable
#print axioms ridgeTaylor_error
#print axioms polynomial_growth_of_remainder
end Wigner.Oval
