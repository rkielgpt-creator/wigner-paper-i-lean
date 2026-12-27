module
public import Mathlib.Analysis.Analytic.Uniqueness
public import InteriorRamp

@[expose] public section

/-!
Reality of the continued interior expression in bp:interior.

The real integral below represents the analytic continuation on the real
part of the chart. It represents the interior expression on the projection.
The actual exterior transform has a separate square-root term.
-/

noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Wigner.Fock
open scoped Interval

variable {V : Set ℂ} {g : ℂ → ℂ} {a b x t : ℝ} {K : Set ℂ}

/-- Reality on the open segment propagates along the entire real trace
of the convex analytic chart. -/
theorem real_trace (hV : Convex ℝ V) (hg : AnalyticOnNhd ℂ g V)
    (ha : (a : ℂ) ∈ V) (hb : (b : ℂ) ∈ V) (hab : a < b)
    (hr : ∀ y ∈ Ioo a b, (g y).im = 0) (hx : (x : ℂ) ∈ V) :
    (g x).im = 0 := by
  let W := Complex.ofReal ⁻¹' V
  have hW : Convex ℝ W := hV.linear_preimage Complex.ofRealCLM.toLinearMap
  have hf : AnalyticOnNhd ℝ (fun y : ℝ => (g y).im) W := by
    intro y hy
    exact (Complex.imCLM.analyticAt _).comp
      (((hg (y : ℂ) hy).restrictScalars (𝕜 := ℝ)).comp
        (f := Complex.ofRealCLM) (Complex.ofRealCLM.analyticAt y))
  obtain ⟨c,hac,hcb⟩ := exists_between hab
  have hc : c ∈ W := real_segment_mem hV ha hb (by rw [uIcc_of_le hab.le]; exact ⟨hac.le,hcb.le⟩)
  have he : (fun y : ℝ => (g y).im) =ᶠ[𝓝 c] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show c ∈ Ioo a b from ⟨hac,hcb⟩)] with y hy
    exact hr y hy
  exact hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hW.isPreconnected hc he hx

/-- The real quotient in the manuscript is integrable. Its assigned value
on the diagonal does not affect either the integral or its convergence. -/
theorem halfHilbert_eq_real (hV : Convex ℝ V) (hg : AnalyticOnNhd ℂ g V)
    (ha : (a : ℂ) ∈ V) (hb : (b : ℂ) ∈ V) (hab : a < b)
    (hr : ∀ y ∈ Ioo a b, (g y).im = 0) (hx : (x : ℂ) ∈ V) :
    let f (u : ℝ) := Real.sqrt ((u - a) * (b - u)) * (((g u).re - (g x).re) / (x - u))
    IntervalIntegrable f volume a b ∧
      halfHilbert g a b x =
        ↑((x - (a + b) / 2) * (g x).re + π⁻¹ * (∫ u in a..b, f u)) := by
  intro f
  let w (u : ℝ) := (↑(Real.sqrt ((u - a) * (b - u))) : ℂ)
  let A (u : ℝ) := w u * dd g x u
  have hc : ContinuousOn A [[a,b]] :=
    (show Continuous w by unfold w; fun_prop).continuousOn.mul
      (dd_continuousOn_segment hV hg ha hb hx)
  have hcast (y : ℝ) (hy : (y : ℂ) ∈ V) : ((g y).re : ℂ) = g y := by
    simpa [real_trace hV hg ha hb hab hr hy] using Complex.re_add_im (g y)
  have he : ∀ᵐ u : ℝ, u ∈ Ι a b → A u = -(f u : ℂ) := by
    have hne : ∀ᵐ u : ℝ, u ≠ x := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with u hux hu
    have huV := real_segment_mem hV ha hb (uIoc_subset_uIcc hu)
    have hd := dd_mul hg hV hx huV
    have hne' : (x : ℂ) - u ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne hux.symm)
    unfold A w f
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_sub,
      hcast u huV, hcast x hx]
    field_simp
    linear_combination -↑(Real.sqrt ((u - a) * (b - u))) * hd
  have hI : (∫ u in a..b, A u) = -↑(∫ u in a..b, f u) := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr_ae he
  constructor
  · rw [intervalIntegrable_iff]
    have hi : Integrable (fun u => -(A u).re) (volume.restrict (Ι a b)) :=
      (Complex.reCLM.integrable_comp hc.intervalIntegrable.def').neg
    apply hi.congr
    change ∀ᵐ u ∂volume.restrict (Ι a b), -(A u).re = f u
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [he] with u hu hu'
    simp [hu hu']
  · rw [halfHilbert, div_mul_eq_mul_div, ← segment_correction hab, hI]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_ofNat, hcast x hx]
    ring

#print axioms real_trace
#print axioms halfHilbert_eq_real

theorem halfHilbert_real (hV : Convex ℝ V) (hg : AnalyticOnNhd ℂ g V)
    (ha : (a : ℂ) ∈ V) (hb : (b : ℂ) ∈ V) (hab : a < b)
    (hr : ∀ y ∈ Ioo a b, (g y).im = 0) (hx : (x : ℂ) ∈ V) :
    (halfHilbert g a b x).im = 0 := by
  rw [(halfHilbert_eq_real hV hg ha hb hab hr hx).2, Complex.ofReal_im]

/-- The analytic continuation is real on every real point of the chart,
including both endpoints of the chord. -/
theorem interiorF_real (hV : Convex ℝ V) (ho : IsOpen V) (hg : AnalyticOnNhd ℂ g V)
    (ha : (a : ℂ) ∈ V) (hb : (b : ℂ) ∈ V) (hab : a < b)
    (hr : ∀ y ∈ Ioo a b, (g y).im = 0) (hx : (x : ℂ) ∈ V) :
    (interiorF g a b x).im = 0 := by
  have hd := ((halfHilbert_slice hV ho ha hb hg _ hx).differentiableAt.hasDerivAt.const_mul
    Complex.I).real_of_complex
  have he : (fun y : ℝ => (Complex.I * halfHilbert g a b y).re) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [(ho.preimage Complex.continuous_ofReal).mem_nhds
      (show x ∈ Complex.ofReal ⁻¹' V from hx)] with y hy
    rw [Complex.I_mul_re, halfHilbert_real hV hg ha hb hab hr hy, neg_zero]
  have hmi := hd.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq he)
  rw [interiorF, Complex.sub_im, Complex.one_im, zero_sub, ← Complex.I_mul_re]
  exact hmi

#print axioms interiorF_real

/-- Complex equality in the Abel limit. It is the physical chord response
itself converging to the continued value on the open projection. -/
theorem interior_chordRamp_limit (hV : Convex ℝ V) (ho : IsOpen V) (hg : AnalyticOnNhd ℂ g V)
    (ha : (a : ℂ) ∈ V) (hb : (b : ℂ) ∈ V)
    (hr : ∀ y ∈ Ioo a b, (g y).im = 0)
    (hL : chordSlice K t =ᵐ[volume] (Ioc a b).indicator (fun u : ℝ =>
      2 * (↑(Real.sqrt ((u - a) * (b - u))) : ℂ) * g u))
    (hx : x ∈ Ioo a b) :
    Tendsto (fun s => 1 - (2 : ℂ)⁻¹ * chordRamp s K t x)
      (𝓝[>] 0) (𝓝 (interiorF g a b x)) := by
  have hab := hx.1.trans hx.2
  have hX : (x : ℂ) ∈ V :=
    real_segment_mem hV ha hb (by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hx)
  have he : ((interiorF g a b x).re : ℂ) = interiorF g a b x := by
    simpa [interiorF_real hV ho hg ha hb hab hr hX] using Complex.re_add_im (interiorF g a b x)
  rw [← he]
  exact interior_chordRamp hV ho hg ha hb hr hL hx

#print axioms interior_chordRamp_limit

end Wigner.Strip.Interior
