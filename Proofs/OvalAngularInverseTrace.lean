module
public import OvalAngularReflection
public import Mathlib.Analysis.Calculus.Deriv.Inverse

@[expose] public section

/-! The analytic trace obtained by composing the interior radial coordinate
with a continuous inverse of the angular coordinate. -/
noncomputable section
namespace Wigner.Oval
open Set Filter Topology

variable {a : ℝ} {v : ℝ → ℂ} {U : Set ℂ} {S A B : ℂ → ℂ}

/-- A continuous right inverse on the upper side suffices for the inverse
derivative rule. The derivative of the radial coordinate in this variable
is the quotient of the two interior derivatives. -/
theorem angular_inverse_trace_deriv
    (hi : ∀ᶠ z in 𝓝 (v a), z ∈ U →
      AnalyticAt ℂ S z ∧ AnalyticAt ℂ A z ∧ deriv A z ≠ 0)
    (hB : ∀ᶠ w in 𝓝 (a : ℂ), ContinuousAt B w)
    (hBI : ∀ᶠ w in 𝓝[{z : ℂ | 0 < z.im}] (a : ℂ), B w ∈ U ∧ A (B w) = w)
    (hBa : B a = v a) :
    ∀ᶠ w in 𝓝[{z : ℂ | 0 < z.im}] (a : ℂ),
      HasDerivAt (S ∘ B) (deriv S (B w) / deriv A (B w)) w := by
  have hlim : Tendsto B (𝓝 (a : ℂ)) (𝓝 (v a)) := by
    rw [← hBa]
    exact hB.self_of_nhds
  have hH : IsOpen {z : ℂ | 0 < z.im} :=
    isOpen_lt continuous_const Complex.continuous_im
  rw [eventually_nhdsWithin_iff] at hBI ⊢
  filter_upwards [hB,hBI.eventually_nhds,hlim.eventually hi] with w hw hx hy hw'
  obtain ⟨hS,hA,hn⟩ := hy (hx.self_of_nhds hw').1
  have he : ∀ᶠ y in 𝓝 w, A (B y) = y := by
    filter_upwards [hH.mem_nhds hw',hx] with y hy hy'
    exact (hy' hy).2
  rw [div_eq_mul_inv]
  exact hS.differentiableAt.hasDerivAt.comp w
    (HasDerivAt.of_local_left_inverse hw hA.differentiableAt.hasDerivAt hn he)

/-- The interior coordinates and their limits in the original angular
parameter, together with a continuous local inverse on the upper side,
give real analyticity of the radial profile. -/
theorem angular_inverse_trace_analyticAt {s : ℝ → ℝ}
    (hi : ∀ᶠ z in 𝓝 (v a), z ∈ U →
      AnalyticAt ℂ S z ∧ AnalyticAt ℂ A z ∧ deriv A z ≠ 0)
    (hb : ∀ᶠ t in 𝓝 a, ContinuousAt S (v t) ∧ ContinuousAt A (v t) ∧
      S (v t) = ↑(s t) ∧ A (v t) = ↑t ∧ deriv v t ≠ 0 ∧
      Tendsto (deriv S) (𝓝[U] (v t)) (𝓝 (↑(deriv s t) / deriv v t)) ∧
      Tendsto (deriv A) (𝓝[U] (v t)) (𝓝 (deriv v t)⁻¹))
    (hB : ∀ᶠ w in 𝓝 (a : ℂ), ContinuousAt B w)
    (hBI : ∀ᶠ w in 𝓝[{z : ℂ | 0 < z.im}] (a : ℂ), B w ∈ U ∧ A (B w) = w)
    (hBt : ∀ᶠ t : ℝ in 𝓝 a, B t = v t) :
    AnalyticAt ℝ s a := by
  have hd := angular_inverse_trace_deriv hi hB hBI hBt.self_of_nhds
  apply angular_trace_analyticAt (hd.mono fun _ h => h.differentiableAt)
  have hpres := Complex.continuous_ofReal.continuousAt (x := a)
  filter_upwards [hb,hBt,hpres.tendsto.eventually hB,
    hpres.tendsto.eventually (eventually_nhdsWithin_iff.mp hBI).eventually_nhds,
    hpres.tendsto.eventually (eventually_nhdsWithin_iff.mp hd).eventually_nhds]
    with t ht he hc hi' hd'
  obtain ⟨hS,_,hSt,_,hn,hSL,hAL⟩ := ht
  have hlim : Tendsto B (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)) (𝓝[U] (v t)) := by
    apply tendsto_nhdsWithin_iff.mpr
    rw [← he]
    exact ⟨hc.continuousWithinAt, (eventually_nhdsWithin_iff.mpr hi').mono (fun _ h => h.1)⟩
  refine ⟨?_,?_,↑(deriv s t),?_⟩
  · rw [← he] at hS
    exact (hS.comp hc).continuousWithinAt
  · exact (congrArg S he).trans hSt
  · have hq := (hSL.div hAL (inv_ne_zero hn)).comp hlim
    rw [div_inv_eq_mul, div_mul_cancel₀ _ hn] at hq
    apply hq.congr'
    exact (eventually_nhdsWithin_iff.mpr hd').mono fun _ h => h.deriv.symm

#print axioms angular_inverse_trace_deriv
#print axioms angular_inverse_trace_analyticAt
end Wigner.Oval
end
