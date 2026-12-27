module
public import CarrierPayment
public import WignerEndpointProperRegionDot

@[expose] public section

/-! Lemma 3.7. The payment from CarrierMixture over a compact mixing set
for the restricted Schwartz form, uniform in the clipped packets. -/

noncomputable section
namespace Wigner.NegativeCorrection
open Filter Real MeasureTheory Set
open scoped ComplexConjugate SchwartzMap

variable {S : Set ℝ}

private theorem integral_mixture_bound {W M C : ℝ} (hs : IsCompact S) (hM : 0 < M)
    (hC : 0 ≤ C) {w g : ℝ → ℂ} (hw : IntegrableOn w S)
    (hw' : (∫ y in S, ‖w y‖) ≤ W) (hg : ∀ y ∈ S, ‖g y‖ ≤ C) :
    ‖(↑(M ^ (1/4:ℝ)) : ℂ) * ∫ y in S, conj (w y) * g y‖ ≤
      W * M ^ (1/4:ℝ) * C := by
  have h : ‖∫ y in S, conj (w y) * g y‖ ≤ W * C := by
    calc
      _ ≤ ∫ y in S, ‖w y‖ * C := by
        apply norm_integral_le_of_norm_le (hw.norm.mul_const C)
        filter_upwards [ae_restrict_mem hs.measurableSet] with y hy
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_left (hg y hy) (norm_nonneg _)
      _ ≤ _ := by rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right hw' hC
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ M ^ (1/4:ℝ))).trans_eq ?_
  ring

/-- The decay estimate for the opposite-frequency pairing. It holds
uniformly over the two packets, their zero-frequency comparison family,
and every negative basis satisfying the displayed weak mixture identities. -/
theorem endpoint_packet_decay {D I : Set ℝ} {f : ℝ → ℝ} {k : ℕ}
    (hk : IndexLE (endpointRestrictedFormDot D f I) k)
    {A W c : ℝ} (hA : 0 ≤ A) (hW : 0 ≤ W) (hc : 0 < c) (hs : IsCompact S) :
    ∀ᶠ M : ℝ in atTop,
    ∀ (e : Fin k → (EndpointTestsDot I)) (u v : (EndpointTestsDot I)) (φ : ℝ → (EndpointTestsDot I)) (w : Fin k → ℝ → ℂ),
      (∀ i j, endpointRestrictedFormDot D f I (e i) (e j) = if i = j then -1 else 0) →
      (∀ i, IntegrableOn (w i) S) →
      (∀ i, (∫ y in S, ‖w i y‖) ≤ W) →
      (∀ p ∈ ({u,v} : Set (EndpointTestsDot I)), ∀ i, endpointRestrictedFormDot D f I p (e i) =
        ↑(M ^ (1/4:ℝ)) * ∫ y in S, conj (w i y) * endpointRestrictedFormDot D f I p (φ y)) →
      ‖endpointRestrictedFormDot D f I u u‖ ≤ A * exp (-c*M) →
      ‖endpointRestrictedFormDot D f I v v‖ ≤ A →
      (∀ y ∈ S, ‖endpointRestrictedFormDot D f I u (φ y)‖ ≤ A * exp (-c*M)) →
      (∀ y ∈ S, ‖endpointRestrictedFormDot D f I v (φ y)‖ ≤ A) →
      ‖endpointRestrictedFormDot D f I u v‖ ≤ exp (-(c/4)*M) := by
  let P := W * A

  have hD : 0 ≤ P := by unfold P; positivity
  filter_upwards [hk.cross_decay (endpointRestrictedForm_hermitian_dot D f I) hA hD hc one_pos (1/4),
    eventually_gt_atTop (0:ℝ)] with M h hM
  simp only [mul_one] at h
  intro e u v φ w he hw hw' hmix huu hvv hu hv
  refine h e u v he ((Complex.re_le_norm _).trans huu)
    ((Complex.re_le_norm _).trans hvv) ?_ ?_
  · intro i
    rw [hmix u (by simp) i]
    refine (integral_mixture_bound hs hM (mul_nonneg hA (exp_pos _).le)
      (hw i) (hw' i) (g := fun y => endpointRestrictedFormDot D f I u (φ y)) hu).trans_eq ?_
    unfold P
    ring
  · intro i
    rw [hmix v (by simp) i]
    refine (integral_mixture_bound hs hM hA (hw i) (hw' i)
      (g := fun y => endpointRestrictedFormDot D f I v (φ y)) hv).trans_eq ?_
    unfold P
    ring

#print axioms endpoint_packet_decay
end Wigner.NegativeCorrection
