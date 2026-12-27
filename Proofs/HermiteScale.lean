module
public import HermiteTailGap

@[expose] public section

/-! Exact scaling, monotonicity and strict positivity of physical Hermite tails. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Set

theorem packet_scale {h : ℝ} (hh : 0 < h) (x : ℝ) :
    packet h (√h*x) = packet 1 x := by
  have ht : (√h*x)^2 / (2*h) = x^2 / (2*1) := by
    rw [mul_pow, sq_sqrt hh.le]
    field_simp
  have hu : √(2/h) * (√h*x) = √(2/1) * x := by
    rw [sqrt_div (by norm_num), ← mul_assoc, div_mul_cancel₀ _ (by positivity), div_one]
  funext u
  rw [packet, packet, ht, hu]

theorem hermite_scale {h : ℝ} (hh : 0 < h) (n : ℕ) (x : ℝ) :
    hermite h n (√h*x) = ((√(√h):ℂ))⁻¹ * hermite 1 n x := by
  rw [hermite, hermite, packet_scale hh, mul_one, sqrt_mul pi_pos.le, sqrt_mul (sqrt_nonneg _),
    div_mul_eq_div_div, Complex.ofReal_div _ (√(√h))]
  ring

theorem tail_scale {h : ℝ} (hh : 0 < h) (n : ℕ) (R : ℝ) :
    hermiteTail h n R = hermiteTail 1 n (R/√h) := by
  let S := fun r : ℝ => {x : ℝ | r < |x|}
  let f := fun (a x : ℝ) => ‖hermite a n x‖^2
  have hm (r : ℝ) : MeasurableSet (S r) := measurableSet_lt measurable_const continuous_abs.measurable
  have hp : 0 < √h := by positivity
  have he (x : ℝ) : (S R).indicator (f h) (√h*x) =
      (√h)⁻¹ * (S (R/√h)).indicator (f 1) x := by
    have ht : √h*x ∈ S R ↔ x ∈ S (R/√h) := by
      simp only [S, Set.mem_ofPred, abs_mul, abs_of_pos hp, div_lt_iff₀ hp, mul_comm (√h)]
    by_cases hx : x ∈ S (R/√h)
    · rw [indicator_of_mem (ht.mpr hx), indicator_of_mem hx]
      unfold f
      rw [hermite_scale hh, norm_mul, norm_inv, Complex.norm_of_nonneg (sqrt_nonneg _),
        mul_pow, inv_pow, sq_sqrt hp.le]
    · rw [indicator_of_notMem (mt ht.mp hx), indicator_of_notMem hx, mul_zero]
  have H := Measure.integral_comp_mul_left ((S R).indicator (f h)) (√h)
  simp_rw [he] at H
  rw [integral_const_mul, integral_indicator (hm _), integral_indicator (hm _),
    abs_of_pos (inv_pos.mpr hp), smul_eq_mul] at H
  exact (mul_left_cancel₀ (inv_ne_zero hp.ne') H).symm

theorem tail_antitone (h : ℝ) (hh : 0 < h) (n : ℕ) : Antitone (hermiteTail h n) := by
  intro a b hab
  have hi := integrable_of_integral_eq_one (hermite_mass hh n)
  exact setIntegral_mono_set hi.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ hx => lt_of_le_of_lt hab hx)

theorem tail_mono_scale {R h h' : ℝ} (hr : 0 ≤ R) (hh : 0 < h) (hle : h ≤ h') (n : ℕ) :
    hermiteTail h n R ≤ hermiteTail h' n R := by
  rw [tail_scale hh, tail_scale (hh.trans_le hle)]
  exact tail_antitone 1 one_pos n
    (div_le_div_of_nonneg_left hr (by positivity) (Real.sqrt_le_sqrt hle))

theorem tail_pos {h : ℝ} (hh : 0 < h) (n : ℕ) (R : ℝ) : 0 < hermiteTail h n R := by
  let A := max R (√(2*n*h))
  have hs : MeasurableSet {x : ℝ | R < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  rw [hermiteTail, integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _)
    (integrable_of_integral_eq_one (hermite_mass hh n)).integrableOn, Measure.restrict_apply' hs]
  have hpos : 0 < volume (Ioi A) := isOpen_Ioi.measure_pos volume ⟨A+1, by simp⟩
  apply hpos.trans_le
  apply measure_mono
  intro x hx
  obtain ⟨hr,hx'⟩ := max_lt_iff.mp (show max R (√(2*n*h)) < x from hx)
  have hp : 0 < x := (sqrt_nonneg _).trans_lt hx'
  have hcut : 2*(n:ℝ)*h ≤ x*x := by
    have he := pow_le_pow_left₀ (sqrt_nonneg _) hx'.le 2
    rw [sq_sqrt (by positivity), sq] at he
    exact he
  have hm := (realRoot.monic_product hp hh.le hcut).1
  have hz := norm_pos_iff.mpr (hermite_zero_ne hh x)
  have hhi := lt_of_lt_of_le (by positivity) (hermite_monic_bound hh hp hcut)
  have hn : ‖hermite h n x‖ ≠ 0 :=
    (mul_ne_zero_iff.mp hhi.ne').2
  exact ⟨pow_ne_zero 2 hn, hr.trans_le (le_abs_self _)⟩

#print axioms hermite_scale
#print axioms tail_scale
#print axioms tail_mono_scale
#print axioms tail_pos
end Wigner.Fock
