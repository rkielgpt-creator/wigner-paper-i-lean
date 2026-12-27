module
public import StripMinorant
public import GammaAngle
public import ResponseIntegrable

@[expose] public section

/-! The diagonal inequality of bp:split on physical Schwartz tests. -/
noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Wigner.Fock
open scoped SchwartzMap

private lemma compare_forms {μ : Measure ℝ} {G E A : ℝ → ℂ}
    (hg : Integrable G μ) (he : Integrable E μ) (ha : Integrable A μ)
    (hp : ∀ t, (G t).re + 1/2 * (E t).re ≤ (A t).re) :
    (∫ t, G t ∂μ).re + 1/2 * (∫ t, E t ∂μ).re ≤ (∫ t, A t ∂μ).re := by
  have hi := integral_mono (hg.re.add (he.re.const_mul (1/2:ℝ))) ha.re hp
  simp only [Pi.add_apply] at hi
  rw [integral_add hg.re (he.re.const_mul (1/2:ℝ)), integral_const_mul,
    integral_re hg, integral_re he, integral_re ha] at hi
  exact hi

def averagedPair (w : ℝ × ℝ → ℂ) {h : ℝ} (hh : 0 < h) (f : 𝓢(ℝ, ℂ)) : ℝ :=
  (2 * π)⁻¹ * (∫ t in Ioo (-π) π, ∫ x, w (t,x) * rotatedProduct hh t f f x).re

variable {r R δ ε : ℝ} {K : Set ℂ} {a b : ℝ → ℝ} {g : ℝ → ℂ → ℂ}

theorem strip_schwartz
    (hk : IsCompact K)
    (hc : ∀ t, ∃ V W, RampChart R δ ε V W K t (a t) (b t) (g t))
    (hp : ∀ t, lineProjection t '' K ⊆ Icc (a t) (b t))
    (hf : ContinuousOn (fun p : ℝ × ℝ => interiorF (g p.1) (a p.1) (b p.1) p.2)
      {p | |p.2| ≤ R})
    (hsmall : stripError R δ ε ≤ 1/2)
    (ha : ∀ t, -r ≤ a t) (hb : ∀ t, b t ≤ r)
    {h : ℝ} (hh : 0 < h) (f : 𝓢(ℝ, ℂ)) :
    averagedPair (cutGamma R a b g) hh f + 1/2 * averagedPair (tailMask r) hh f ≤
      ‖f.toLp 2 (volume : Measure ℝ)‖ ^ 2 - (∫ z in K, wigner h f f z.re z.im).re := by
  have heq := congrArg Complex.re (angular_response hk hc hp hh f f)
  have hcon : (2 * (π:ℂ))⁻¹ = ((↑((2 * π)⁻¹)) : ℂ) := by push_cast; rfl
  have hself : inner ℂ (f.toLp 2 (volume : Measure ℝ)) (f.toLp 2) =
      (‖f.toLp 2 (volume : Measure ℝ)‖ : ℂ)^2 := inner_self_eq_norm_sq_to_K _
  rw [Complex.sub_re, hself, ← Complex.ofReal_pow, Complex.ofReal_re,
    hcon, Complex.re_ofReal_mul] at heq
  have hG (p : ℝ × ℝ) : ‖cutGamma R a b g p‖ ≤ stripError R δ ε := by
    obtain ⟨_,_,ht⟩ := hc p.1
    exact ht.gamma_bound p.2
  have hE (p : ℝ × ℝ) : ‖tailMask r p‖ ≤ 1 := by unfold tailMask; split <;> simp
  have h0 := (norm_nonneg _).trans (hG (0,0))
  obtain ⟨ig,ag⟩ := bounded_angle (gamma_measurable hf) h0 hG hh f f
  obtain ⟨ie,ae⟩ := bounded_angle (tail_measurable r) zero_le_one hE hh f f
  have hw := angular_response_integrable hk hc hp hh f f
  unfold averagedPair
  rw [← heq, mul_left_comm (1/2 : ℝ), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply compare_forms ag ae hw
  intro t
  obtain ⟨_,_,ht⟩ := hc t
  apply compare_forms (ig t) (ie t) (physical_line_integrable ht hk (hp t) hh f f)
  intro x
  simp only [rotatedProduct, Complex.mul_conj, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (ht.line_minorant hsmall (ha t) (hb t) x)
    (Complex.normSq_nonneg _)

#print axioms strip_schwartz
end Wigner.Strip.Interior
