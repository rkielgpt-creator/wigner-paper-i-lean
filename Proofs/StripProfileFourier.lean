module
public import StripProfilePhase
public import AngularDecayContour
public import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section

/-! Quantitative Fourier extraction in Section 8. A single geometric majorant
at height t handles the negative tail and both ranges of positive frequencies. -/
noncomputable section
namespace Wigner.Oval.StripProfile
open Real Set MeasureTheory Wigner.Strip.Interior

def lineCoeff (g : ℝ → ℂ) (n : ℤ) : ℂ :=
  (2 * (π : ℂ))⁻¹ * ∫ x in Ioo (-π) π, Complex.exp (-(n:ℂ) * x * Complex.I) * g x

theorem lineCoeff_neg (g : ℝ → ℂ) (j : ℕ) :
    lineCoeff g (-(j:ℤ)) = coeff j g := by
  rw [coeff,intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    integral_Ioc_eq_integral_Ioo,lineCoeff]
  simp only [Int.cast_neg, Int.cast_natCast,neg_neg,← Complex.exp_natCast_mul,mul_assoc]

def geomWeight (t : ℝ) (n : ℤ) : ℝ := exp (-(t/2) * |(n:ℝ)|)

theorem geomWeight_summable {t : ℝ} (ht : 0 < t) : Summable (geomWeight t) := by
  have hg := summable_geometric_of_lt_one (exp_pos (-(t/2))).le
    (exp_lt_one_iff.mpr (by linarith))
  have hh : Summable (fun k : ℕ => exp (-(t/2)*(k:ℝ))) := by
    simpa only [← exp_natCast_mul, mul_comm] using hg
  rw [summable_int_iff_summable_nat_and_neg]
  simp only [geomWeight,Int.cast_natCast,Nat.abs_cast,Int.cast_neg,abs_neg]
  exact ⟨hh,hh⟩

set_option maxHeartbeats 1000000 in
/-- Pointwise Fourier inversion with a prescribed (summable) majorant. -/
theorem norm_le_majorant {g : ℝ → ℂ} (hc : Continuous g)
    (hp : Function.Periodic g (2*π)) {t : ℝ} (ht : 0 < t) (P : ℝ)
    (hb : ∀ n, ‖lineCoeff g n‖ ≤ P * geomWeight t n) (x : ℝ) :
    ‖g x‖ ≤ P * ∑' n, geomWeight t n := by
  let _ : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  let G : C(AddCircle (2 * π), ℂ) :=
    ⟨hp.lift,continuous_coinduced_dom.mpr hc⟩
  have he (n : ℤ) : AddCircle.fourierCoeff G n = lineCoeff g n := by
    rw [AddCircle.fourierCoeff_eq_intervalIntegral G n (-π),show -π + 2*π = π by ring,
      intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
      integral_Ioc_eq_integral_Ioo,Complex.real_smul,one_div,Complex.ofReal_inv,
      Complex.ofReal_mul,Complex.ofReal_ofNat,lineCoeff]
    refine congrArg (fun z : ℂ => (2 * (π:ℂ))⁻¹ * z) ?_
    apply setIntegral_congr_fun isOpen_Ioo.measurableSet
    intro u _
    dsimp only
    rw [smul_eq_mul,AddCircle.fourier_coe_apply]
    have hx : (2 * (π:ℂ) * Complex.I * ↑(-n) * ↑u / ↑(2*π : ℝ)) =
        -(n:ℂ) * u * Complex.I := by
      have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
      push_cast
      field_simp
    rw [hx]
    rfl
  have hs := (geomWeight_summable ht).mul_left P
  have hG : Summable (AddCircle.fourierCoeff G) :=
    .of_norm_bounded hs fun n => by rw [he]; exact hb n
  have hsum := AddCircle.hasSum_fourier_series_apply_of_summable hG (x : AddCircle (2*π))
  change ‖G (x : AddCircle (2*π))‖ ≤ _
  rw [← hsum.tsum_eq,← tsum_mul_left]
  apply (norm_tsum_le_tsum_norm hsum.summable.norm).trans
  apply hsum.summable.norm.tsum_le_tsum _ hs
  intro n
  rw [norm_smul,AddCircle.fourier_apply,Circle.norm_coe,mul_one,he]
  exact hb n

def atHeight (f : ℂ → ℂ) (v : ℝ) (x : ℝ) : ℂ := f (x + v * Complex.I)

variable {f : ℂ → ℂ} {t s L P : ℝ}

theorem lineCoeff_shift {σ v : ℝ} (hf : AnalyticOnNhd ℂ f (angleBand σ))
    (hp : Function.Periodic (fun x : ℝ => f x) (2*π)) (hv : |v| ≤ σ) (n : ℤ) :
    ‖lineCoeff (fun x : ℝ => f x) n‖ = exp ((n:ℝ)*v) * ‖lineCoeff (atHeight f v) n‖ := by
  have he (x : ℝ) :
      Complex.exp (-(n : ℂ) * (x + v * Complex.I) * Complex.I) * f (x + v * Complex.I) =
      (exp ((n:ℝ)*v) : ℂ) * (Complex.exp (-(n : ℂ)*x*Complex.I) * atHeight f v x) := by
    have h : -(n : ℂ) * (x + v * Complex.I) * Complex.I =
        ↑((n:ℝ)*v) + -(n:ℂ)*x*Complex.I := by
      push_cast
      rw [mul_add,add_mul, mul_assoc (-(n:ℂ)) ((v:ℂ)*Complex.I),
        mul_assoc (v:ℂ),Complex.I_mul_I]
      ring
    rw [h,Complex.exp_add,← Complex.ofReal_exp,mul_assoc]
    rfl
  unfold lineCoeff
  rw [angular_contour_shift hf hp n hv]
  simp_rw [he]
  rw [integral_const_mul,mul_left_comm,norm_mul,Complex.norm_of_nonneg (exp_pos _).le]

theorem lineCoeff_bound {g : ℝ → ℂ} (hg : ∀ x, ‖g x‖ ≤ P) (n : ℤ) :
    ‖lineCoeff g n‖ ≤ P := by
  apply norm_angular_average_le
  intro x
  rw [norm_mul,norm_angular_phase,Complex.ofReal_im,mul_zero,exp_zero,one_mul]
  exact hg x

/-- If the value at height t exceeds the cost of the two tails, a low
positive-sign coefficient must be large after weighting by exp(sj). -/
theorem fourier_gain (ht : 0 < t) (hs : 2*t ≤ s) (hP : 0 ≤ P)
    (hf : AnalyticOnNhd ℂ f (angleBand (2*t)))
    (hp : Function.Periodic (fun x : ℝ => f x) (2*π))
    (h₀ : ∀ x : ℝ, ‖f x‖ ≤ P)
    (h₂ : ∀ x, ‖atHeight f (2*t) x‖ ≤ P * exp (t*L/8))
    (h₁ : ∃ x, P * (∑' n, geomWeight t n) < ‖atHeight f t x‖) :
    ∃ j : ℕ, (j:ℝ) ≤ L/4 ∧ P ≤ exp (s*j) * ‖coeff j (fun x : ℝ => f x)‖ := by
  have hv : |t| ≤ 2*t := by rw [abs_of_pos ht]; linarith
  have hband (x : ℝ) : (x:ℂ) + t * Complex.I ∈ angleBand (2*t) := by
    simpa [angleBand] using hv
  have hc : Continuous (atHeight f t) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (hf _ (hband x)).continuousAt.comp (f := fun u : ℝ => (u:ℂ) + t * Complex.I)
      (show ContinuousAt (fun u : ℝ => (u:ℂ) + t * Complex.I) x by fun_prop)
  have hper : Function.Periodic (atHeight f t) (2*π) := by
    intro x
    unfold atHeight
    rw [Complex.ofReal_add,add_right_comm]
    exact angleBand_period (by positivity) hf hp _ (hband x)
  obtain ⟨x,hx⟩ := h₁
  by_contra! hmiss
  apply hx.not_ge
  refine norm_le_majorant hc hper ht P ?_ x
  intro n
  apply le_of_mul_le_mul_left _ (exp_pos ((n:ℝ)*t))
  rw [← lineCoeff_shift hf hp hv,geomWeight,mul_left_comm,← exp_add]
  by_cases hn : 0 ≤ n
  · have hn' : (0:ℝ) ≤ n := by exact_mod_cast hn
    apply (lineCoeff_bound h₀ n).trans
    apply le_mul_of_one_le_right hP
    rw [one_le_exp_iff,abs_of_nonneg hn']
    nlinarith
  · let j := n.natAbs
    have he : n = -(j:ℤ) := by unfold j; omega
    rw [he,Int.cast_neg,Int.cast_natCast,abs_neg,Nat.abs_cast]
    by_cases hj : (j:ℝ) ≤ L/4
    · rw [lineCoeff_neg]
      have h := hmiss j hj
      have h' : ‖coeff j (fun x : ℝ => f x)‖ ≤ P * exp (-(s*j)) := by
        rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
        exact h.le
      apply h'.trans
      apply mul_le_mul_of_nonneg_left _ hP
      apply exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    · rw [lineCoeff_shift hf hp (show |2*t| ≤ 2*t from (abs_of_pos (by positivity)).le)]
      apply (mul_le_mul_of_nonneg_left (lineCoeff_bound h₂ (-(j:ℤ))) (exp_pos _).le).trans
      rw [Int.cast_neg,Int.cast_natCast,mul_left_comm,← exp_add]
      apply mul_le_mul_of_nonneg_left _ hP
      apply exp_le_exp.mpr
      nlinarith [mul_lt_mul_of_pos_left (lt_of_not_ge hj) ht]


/-- A nonzero coefficient of a half-periodic trace has even index. -/
theorem even_of_coeff_ne_zero {g : ℝ → ℂ} (hp : Function.Periodic g π) {j : ℕ}
    (hj : coeff j g ≠ 0) : Even j := by
  by_contra h
  have ho : Odd j := Nat.not_even_iff_odd.mp h
  let F := fun t : ℝ => Complex.exp (t * Complex.I)^j * g t
  have hp' (x : ℝ) : g (x+2*π) = g x := by
    rw [two_mul,← add_assoc,hp _,hp _]
  have hF : Function.Periodic F (2*π) := by
    intro x
    simp only [F,hp' x,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,
      add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
  have hi := hF.intervalIntegral_add_eq (-π+π) (-π)
  rw [show -π+π+2*π = π+π by ring,show -π+2*π = π by ring,
    ← intervalIntegral.integral_comp_add_right] at hi
  have ha (x : ℝ) : F (x+π) = -F x := by
    simp only [F,hp x,Complex.ofReal_add,add_mul,Complex.exp_add,
      Complex.exp_pi_mul_I,mul_neg_one,ho.neg_pow,neg_mul]
  simp_rw [ha] at hi
  rw [intervalIntegral.integral_neg] at hi
  have hz : (∫ t in -π..π, F t) = 0 := by
    exact (mul_eq_zero.mp (show (2:ℂ) * (∫ t in -π..π, F t) = 0 by
      rw [two_mul,← neg_eq_iff_add_eq_zero]
      exact hi)).resolve_left two_ne_zero
  exact hj (by rw [coeff]; change _ * (∫ t in -π..π, F t) = 0; rw [hz,mul_zero])

#print axioms even_of_coeff_ne_zero
#print axioms fourier_gain
open Filter

/-- With the three height bounds of Section 8, the extracted constant is
uniform in L. The family need not vary continuously with this parameter. -/
theorem exponential_fourier_gain (ht : 0 < t) (hs : 2*t ≤ s) {c C M : ℝ}
    (hc : 0 < c) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ L : ℝ in Filter.atTop, ∀ f : ℂ → ℂ,
      AnalyticOnNhd ℂ f (angleBand (2*t)) →
      Function.Periodic (fun x : ℝ => f x) (2*π) →
      (∀ x : ℝ, ‖f x‖ ≤ M) →
      (∀ x, ‖atHeight f (2*t) x‖ ≤ M * exp (t*L/8)) →
      (∃ x, C * exp (c*L) ≤ ‖atHeight f t x‖) →
      ∃ j : ℕ, (j:ℝ) ≤ L/4 ∧ A * exp (c*L) ≤ exp (s*j) * ‖coeff j (fun x : ℝ => f x)‖ ∧
        (Function.Periodic (fun x : ℝ => f x) π → Even j) := by
  let S := ∑' n, geomWeight t n
  have hS : 0 ≤ S := tsum_nonneg fun n => (exp_pos _).le
  let A := C / (S+1)
  have hA : 0 < A := by unfold A; positivity
  have hj : A * S < C := by
    have he : A*(S+1) = C := div_mul_cancel₀ _ (by positivity)
    linarith
  have hlim : Filter.Tendsto (fun L : ℝ => A * exp (c*L)) Filter.atTop Filter.atTop :=
    (tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop hc)).const_mul_atTop hA
  refine ⟨A,hA,?_⟩
  filter_upwards [hlim.eventually_ge_atTop M] with L hL f hf hp h₀ h₂ h₁
  obtain ⟨x,hx⟩ := h₁
  have hx' : A * exp (c*L) * S < ‖atHeight f t x‖ := by
    rw [mul_right_comm]
    exact (mul_lt_mul_of_pos_right hj (exp_pos _)).trans_le hx
  obtain ⟨j,hj',hg⟩ := fourier_gain (L:=L) (P:=A * exp (c*L)) ht hs (by positivity)
    hf hp (fun x => (h₀ x).trans hL)
    (fun x => (h₂ x).trans (mul_le_mul_of_nonneg_right hL (exp_pos _).le)) ⟨x,hx'⟩
  refine ⟨j,hj',hg,fun hp' => even_of_coeff_ne_zero hp' ?_⟩
  intro hz
  rw [hz,norm_zero,mul_zero] at hg
  exact (mul_pos hA (exp_pos _)).not_ge hg

#print axioms exponential_fourier_gain
end Wigner.Oval.StripProfile
