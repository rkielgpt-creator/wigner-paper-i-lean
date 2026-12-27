module
public import CarrierPayment
public import SchwartzSubgraph

@[expose] public section

/-!
# Moving mixtures in the subgraph form

Paper I, Lemma 3.4. At width squared `a/M`, the normalization of the
mixture is `(M/a)^(1/4)`. We use the weak form of the mixture identity
against the two test packets. The coefficient bound is uniform in the
frequency. There is no regularity requirement on its dependence on M.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Filter Real MeasureTheory Set
open scoped ComplexConjugate SchwartzMap

private theorem integral_mixture_bound {W a M C : ℝ} (ha : 0 < a) (hM : 0 < M)
    (hC : 0 ≤ C) {w g : ℝ → ℂ} (hw : IntegrableOn w (Icc (-a) a))
    (hw' : (∫ y in Icc (-a) a, ‖w y‖) ≤ W) (hg : ∀ y ∈ Icc (-a) a, ‖g y‖ ≤ C) :
    ‖(↑((M / a) ^ (1/4:ℝ)) : ℂ) * ∫ y in Icc (-a) a, conj (w y) * g y‖ ≤
      (a ^ (1/4:ℝ))⁻¹ * W * M ^ (1/4:ℝ) * C := by
  have h : ‖∫ y in Icc (-a) a, conj (w y) * g y‖ ≤ W * C := by
    calc
      _ ≤ ∫ y in Icc (-a) a, ‖w y‖ * C := by
        apply norm_integral_le_of_norm_le (hw.norm.mul_const C)
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_left (hg y hy) (norm_nonneg _)
      _ ≤ _ := by rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right hw' hC
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (M/a) ^ (1/4:ℝ))).trans_eq ?_
  rw [Real.div_rpow hM.le ha.le, div_eq_mul_inv]; ring

/-- The decay estimate for the opposite-frequency pairing. It holds
uniformly over the two packets, their zero-frequency comparison family,
and every negative basis satisfying the displayed weak mixture identities. -/
theorem subgraph_packet_decay {f : ℝ → ℝ} {k : ℕ}
    (hk : IndexLE (subgraphForm f) k)
    {A W c a : ℝ} (hA : 1 ≤ A) (hW : 0 ≤ W) (hc : 0 < c) (ha : 0 < a) :
    ∀ᶠ M : ℝ in atTop,
    ∀ (e : Fin k → 𝓢(ℝ, ℂ)) (u v : 𝓢(ℝ, ℂ)) (φ : ℝ → 𝓢(ℝ, ℂ)) (w : Fin k → ℝ → ℂ),
      (∀ i j, subgraphForm f (e i) (e j) = if i = j then -1 else 0) →
      (∀ i, IntegrableOn (w i) (Icc (-a) a)) →
      (∀ i, (∫ y in Icc (-a) a, ‖w i y‖) ≤ W) →
      (∀ p ∈ ({u,v} : Set 𝓢(ℝ, ℂ)), ∀ i, subgraphForm f p (e i) =
        ↑((M / a) ^ (1/4:ℝ)) * ∫ y in Icc (-a) a, conj (w i y) * subgraphForm f p (φ y)) →
      ‖subgraphForm f u u‖ ≤ A * exp (-c*a*M) →
      ‖subgraphForm f v v‖ ≤ 1 →
      (∀ y ∈ Icc (-a) a, ‖subgraphForm f u (φ y)‖ ≤ A * exp (-c*a*M)) →
      (∀ y ∈ Icc (-a) a, ‖subgraphForm f v (φ y)‖ ≤ 1) →
      ‖subgraphForm f u v‖ ≤ exp (-(c/4)*a*M) := by
  let D := (a ^ (1/4:ℝ))⁻¹ * W * A
  have hA' : 0 ≤ A := zero_le_one.trans hA
  have hD : 0 ≤ D := by unfold D; positivity
  filter_upwards [hk.cross_decay (subgraphForm_hermitian f) hA' hD hc ha (1/4),
    eventually_gt_atTop (0:ℝ)] with M h hM
  intro e u v φ w he hw hw' hmix huu hvv hu hv
  refine h e u v he ((Complex.re_le_norm _).trans huu)
    ((Complex.re_le_norm _).trans (hvv.trans hA)) ?_ ?_
  · intro i
    rw [hmix u (by simp) i]
    refine (integral_mixture_bound ha hM (mul_nonneg hA' (exp_pos _).le)
      (hw i) (hw' i) (g := fun y => subgraphForm f u (φ y)) hu).trans_eq ?_
    unfold D
    ring
  · intro i
    rw [hmix v (by simp) i]
    refine (integral_mixture_bound ha hM hA' (hw i) (hw' i)
      (g := fun y => subgraphForm f v (φ y)) (fun y hy => (hv y hy).trans hA)).trans_eq ?_
    unfold D
    ring

#print axioms subgraph_packet_decay
end Wigner.NegativeCorrection
