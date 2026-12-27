module
public import PaperOneTrapassoSineTail
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Literal finite symmetric Hilbert-kernel Fourier multiplier, h = 1

Independent Lean source for the essential finite-truncation calculation
in Trapasso, arXiv:2612.40076v1, Proposition 3.2, PDF p.6. The physical
momentum variable is p=2πξ, so the Fourier phase is exp(-i p t) and the
kernel still has denominator 2π i t. We keep its precise sign: below
an epigraph graph minus half the identity corresponds to the kernel;
the epigraph itself has half the identity MINUS this kernel.

The finite symmetric cutoff multiplier below is EXACTLY the scalar
Fourier integral of the truncated 1/(2π i t) kernel, and the uniform
bound by 6/π holds for every physical frequency difference and every
positive finite cutoff. The eventual π/2 Dirichlet limit and full
Schwartz graph representation are separate remaining proof steps.
No native verification yet. No new analytic boundedness assumption.
-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Real Set MeasureTheory Complex
open scoped Interval ComplexConjugate

/-- Sinc substitution on any positive finite truncation, allowing a
negative frequency difference and hence a reversed scaled interval. -/
theorem scaledSineIntegral_eq_dot (s : ℝ) {ε H : ℝ} (hε : 0 < ε) (hEH : ε ≤ H) :
    (∫ t in ε..H, Real.sin (s*t)/t) =
      ∫ x in (s*ε)..(s*H), Real.sinc x := by
  by_cases hs : s=0
  · simp [hs]
  have hs' : (∫ t in ε..H, Real.sin (s*t)/t) =
      ∫ t in ε..H, s*Real.sinc (s*t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hEH] at ht
    have ht0 : t ≠ 0 := (hε.trans_le ht.1).ne'
    change Real.sin (s*t)/t = s*Real.sinc (s*t)
    rw [Real.sinc_of_ne_zero (mul_ne_zero hs ht0)]
    field_simp [hs,ht0]
  rw [hs',intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left Real.sinc hs,smul_eq_mul]
  rw [← mul_assoc,mul_inv_cancel₀ hs,one_mul]

theorem scaledSineIntegral_abs_le_dot (s : ℝ) {ε H : ℝ} (hε : 0 < ε) (hEH : ε ≤ H) :
    |∫ t in ε..H, Real.sin (s*t)/t| ≤ 6 := by
  rw [scaledSineIntegral_eq_dot s hε hEH]
  exact sineIntegral_abs_le_dot _ _

/-- Physical h=1 Fourier factor for the Hilbert kernel. Its explicit
real/imaginary expression is convenient for pairing t with −t. -/
def physicalHilbertFourierTermDot (s t : ℝ) : ℂ :=
    ((-Real.sin (s*t)/(2*Real.pi*t) : ℝ) : ℂ) -
      ((Real.cos (s*t)/(2*Real.pi*t) : ℝ) : ℂ)*Complex.I

/-- Exact exponential convention, with no 2π frequency-normalization
ambiguity: s is the physical momentum difference. -/
theorem physicalHilbertFourierTerm_exp_dot (s t : ℝ) (ht : t ≠ 0) :
    physicalHilbertFourierTermDot s t =
      Complex.exp (((-(s*t):ℝ):ℂ)*Complex.I) /
        (2*(Real.pi:ℂ)*Complex.I*(t:ℂ)) := by
  have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht' : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hd : 2*(Real.pi:ℂ)*Complex.I*(t:ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero) ht'
  apply (eq_div_iff hd).2
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
    Real.cos_neg,Real.sin_neg]
  unfold physicalHilbertFourierTermDot
  push_cast
  field_simp [hp,ht']
  ring_nf
  simp [Complex.I_sq]

/-- Pairing positive and negative offsets cancels the cosine part,
leaving the real sine term with the negative sign from e^{-ist}. -/
theorem physicalHilbertFourierTerm_reflect_dot (s t : ℝ) (ht : t ≠ 0) :
    physicalHilbertFourierTermDot s t + physicalHilbertFourierTermDot s (-t) =
      ((-((Real.sin (s*t))/t)/Real.pi : ℝ):ℂ) := by
  unfold physicalHilbertFourierTermDot
  have hs : s*(-t)=-(s*t) := by ring
  rw [hs,Real.sin_neg,Real.cos_neg]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
    Complex.ofReal_ne_zero.mpr ht]
  ring

/-- Continuity of the exact integrand on every closed interval avoiding 0. -/
theorem physicalHilbertFourierTerm_continuousOn_dot (s : ℝ) {a b : ℝ}
    (h0 : ∀ t ∈ uIcc a b, t ≠ 0) :
    ContinuousOn (physicalHilbertFourierTermDot s) (uIcc a b) := by
  have hd (t : ℝ) (ht : t ∈ uIcc a b) : 2*Real.pi*t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (h0 t ht)
  have hn₁ : Continuous (fun t : ℝ => -Real.sin (s*t)) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).neg
  have hn₂ : Continuous (fun t : ℝ => Real.cos (s*t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hdC : Continuous (fun t : ℝ => 2*Real.pi*t) := continuous_const.mul continuous_id
  have h₁ := hn₁.continuousOn.div hdC.continuousOn hd
  have h₂ := hn₂.continuousOn.div hdC.continuousOn hd
  unfold physicalHilbertFourierTermDot
  exact (Complex.continuous_ofReal.comp_continuousOn h₁).sub
    ((Complex.continuous_ofReal.comp_continuousOn h₂).mul continuous_const.continuousOn)

/-- Sum of the two truncated interval integrals. This equals the
ordinary set integral over ε<|t|<H; single endpoints have measure zero. -/
def physicalTruncatedHilbertMultiplierDot (ε H s : ℝ) : ℂ :=
    (∫ t in ε..H, physicalHilbertFourierTermDot s t) +
      (∫ t in (-H)..(-ε), physicalHilbertFourierTermDot s t)

/-- Exact finite-cutoff scalar multiplier. This is a necessary
one-dimensional ingredient of the graph representation. -/
theorem physicalTruncatedHilbertMultiplier_sine_dot (s : ℝ) {ε H : ℝ}
    (hε : 0 < ε) (hEH : ε ≤ H) :
    physicalTruncatedHilbertMultiplierDot ε H s =
      ((-(∫ t in ε..H, Real.sin (s*t)/t)/Real.pi : ℝ):ℂ) := by
  have hp (t : ℝ) (ht : t ∈ uIcc ε H) : t ≠ 0 := by
    rw [uIcc_of_le hEH] at ht
    exact (hε.trans_le ht.1).ne'
  have hn (t : ℝ) (ht : t ∈ uIcc (-H) (-ε)) : t ≠ 0 := by
    rw [uIcc_of_le (neg_le_neg hEH)] at ht
    exact (ht.2.trans_lt (neg_neg_of_pos hε)).ne
  have h₁ : IntervalIntegrable (physicalHilbertFourierTermDot s) volume ε H :=
    (physicalHilbertFourierTerm_continuousOn_dot s hp).intervalIntegrable
  have hmap : Set.MapsTo (fun t : ℝ => -t) (uIcc ε H) (uIcc (-H) (-ε)) := by
    intro t ht
    rw [uIcc_of_le hEH] at ht
    rw [uIcc_of_le (neg_le_neg hEH)]
    exact ⟨neg_le_neg ht.2,neg_le_neg ht.1⟩
  have h₂' : IntervalIntegrable (fun t => physicalHilbertFourierTermDot s (-t)) volume ε H :=
    ((physicalHilbertFourierTerm_continuousOn_dot s hn).comp'
      continuous_neg.continuousOn hmap).intervalIntegrable
  unfold physicalTruncatedHilbertMultiplierDot
  rw [← intervalIntegral.integral_comp_neg (a:=ε) (b:=H) (physicalHilbertFourierTermDot s),
    ← intervalIntegral.integral_add h₁ h₂']
  calc
    _ = ∫ t in ε..H, ((-((Real.sin (s*t))/t)/Real.pi : ℝ):ℂ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact physicalHilbertFourierTerm_reflect_dot s t (hp t ht)
    _ = _ := by
      rw [intervalIntegral.integral_ofReal]
      simp only [div_eq_mul_inv,neg_mul,intervalIntegral.integral_neg,
        intervalIntegral.integral_mul_const]

/-- The unbundled finite symmetric cutoff is exactly a union of two
ordinary open intervals. -/
theorem physicalTruncationSet_eq_dot {ε H : ℝ} (hε : 0 < ε) :
    {t : ℝ | ε < |t| ∧ |t| < H} = Ioo ε H ∪ Ioo (-H) (-ε) := by
  ext t
  change (ε < |t| ∧ |t| < H) ↔ (ε < t ∧ t < H) ∨ (-H < t ∧ t < -ε)
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    exact ⟨Or.inl,fun h => h.elim id (fun h => False.elim (by linarith [h.2]))⟩
  · have ht' : t < 0 := lt_of_not_ge ht
    rw [abs_of_neg ht']
    constructor
    · intro h
      exact Or.inr ⟨by linarith [h.2],by linarith [h.1]⟩
    · intro h
      rcases h with h|h
      · exfalso;linarith [h.1]
      · exact ⟨by linarith [h.2],by linarith [h.1]⟩

/-- Exact symmetric cutoff as the ordinary set integral of the
actual exponential Hilbert factor. Endpoint choices are null. -/
theorem physicalTruncatedHilbertMultiplier_integral_dot (s : ℝ) {ε H : ℝ}
    (hε : 0 < ε) (hEH : ε ≤ H) :
    (∫ t in {t : ℝ | ε < |t| ∧ |t| < H},
        Complex.exp (((-(s*t):ℝ):ℂ)*Complex.I) /
          (2*(Real.pi:ℂ)*Complex.I*(t:ℂ))) =
      physicalTruncatedHilbertMultiplierDot ε H s := by
  let K : Set ℝ := {t : ℝ | ε < |t| ∧ |t| < H}
  have hK : K = Ioo ε H ∪ Ioo (-H) (-ε) := physicalTruncationSet_eq_dot hε
  have hm : MeasurableSet K := by rw [hK];exact measurableSet_Ioo.union measurableSet_Ioo
  have hp (t : ℝ) (ht : t ∈ uIcc ε H) : t ≠ 0 := by
    rw [uIcc_of_le hEH] at ht
    exact (hε.trans_le ht.1).ne'
  have hn (t : ℝ) (ht : t ∈ uIcc (-H) (-ε)) : t ≠ 0 := by
    rw [uIcc_of_le (neg_le_neg hEH)] at ht
    exact (ht.2.trans_lt (neg_neg_of_pos hε)).ne
  have h₁ : IntervalIntegrable (physicalHilbertFourierTermDot s) volume ε H :=
    (physicalHilbertFourierTerm_continuousOn_dot s hp).intervalIntegrable
  have h₂ : IntervalIntegrable (physicalHilbertFourierTermDot s) volume (-H) (-ε) :=
    (physicalHilbertFourierTerm_continuousOn_dot s hn).intervalIntegrable
  have hj₁ := (intervalIntegrable_iff_integrableOn_Ioo_of_le hEH).mp h₁
  have hj₂ := (intervalIntegrable_iff_integrableOn_Ioo_of_le (neg_le_neg hEH)).mp h₂
  have hd : Disjoint (Ioo ε H) (Ioo (-H) (-ε)) := by
    refine Set.disjoint_left.mpr ?_
    intro t ht₁ ht₂
    linarith [ht₁.1,ht₂.2]
  calc
    _ = ∫ t in K, physicalHilbertFourierTermDot s t := by
      apply setIntegral_congr_fun hm
      intro t ht
      exact (physicalHilbertFourierTerm_exp_dot s t
        (fun hz => by have hh := ht.1;rw [hz,abs_zero] at hh;linarith)).symm
    _ = (∫ t in Ioo ε H, physicalHilbertFourierTermDot s t) +
          (∫ t in Ioo (-H) (-ε), physicalHilbertFourierTermDot s t) := by
      rw [hK,setIntegral_union hd measurableSet_Ioo hj₁ hj₂]
    _ = _ := by
      unfold physicalTruncatedHilbertMultiplierDot
      rw [intervalIntegral.integral_of_le hEH,
        intervalIntegral.integral_of_le (neg_le_neg hEH),
        integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]

/-- Explicit uniform scalar bound for the
finite cutoff, independent of graph value and Fourier variable. -/
theorem physicalTruncatedHilbertMultiplier_norm_le_dot (s : ℝ) {ε H : ℝ}
    (hε : 0 < ε) (hEH : ε ≤ H) :
    ‖physicalTruncatedHilbertMultiplierDot ε H s‖ ≤ 6/Real.pi := by
  rw [physicalTruncatedHilbertMultiplier_sine_dot s hε hEH,
    Complex.norm_real,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos Real.pi_pos]
  exact (div_le_div_iff_of_pos_right Real.pi_pos).2 (scaledSineIntegral_abs_le_dot s hε hEH)

#print axioms scaledSineIntegral_eq_dot
#print axioms scaledSineIntegral_abs_le_dot
#print axioms physicalHilbertFourierTerm_exp_dot
#print axioms physicalHilbertFourierTerm_reflect_dot
#print axioms physicalHilbertFourierTerm_continuousOn_dot
#print axioms physicalTruncatedHilbertMultiplier_sine_dot
#print axioms physicalTruncationSet_eq_dot
#print axioms physicalTruncatedHilbertMultiplier_integral_dot
#print axioms physicalTruncatedHilbertMultiplier_norm_le_dot
end Wigner.PaperOneTrapasso
