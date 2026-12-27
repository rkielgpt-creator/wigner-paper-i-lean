module
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import AbelPrincipal
public import InteriorReal

@[expose] public section

/-!
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team, bounded planar setup.tex
93 and 106-130 (690a0efe). Identify the actual symmetric principal value
at interior points with Account 5's analytically continued half transform.
-/
noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Wigner.Fock
open scoped Interval
variable {V : Set ℂ} {g : ℂ → ℂ} {a b x : ℝ}

set_option maxHeartbeats 1200000 in
theorem principal_chord (hV : Convex ℝ V) (ho : IsOpen V) (hg : AnalyticOnNhd ℂ g V)
    (ha : (a : ℂ) ∈ V) (hb : (b : ℂ) ∈ V)
    (hr : ∀ y ∈ Ioo a b, (g y).im = 0) (hx : x ∈ Ioo a b) :
    Tendsto (fun s : ℝ => π⁻¹ * ∫ u in a..b, if s < |x-u| then
      Real.sqrt ((u-a)*(b-u)) * (g u).re / (x-u) else 0) (𝓝[>] 0)
      (𝓝 ((x - (a+b)/2)*(g x).re + π⁻¹ * ∫ u in a..b,
        Real.sqrt ((u-a)*(b-u)) * (((g u).re - (g x).re)/(x-u)))) := by
  have hab := hx.1.trans hx.2
  have hX : (x:ℂ) ∈ V :=
    real_segment_mem hV ha hb (by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hx)
  let f (u : ℝ) := Real.sqrt ((u-a)*(b-u)) * (g u).re
  have hc : ContinuousOn (fun u : ℝ => g u) [[a,b]] :=
    hg.continuousOn.comp Complex.continuous_ofReal.continuousOn (real_segment_mem hV ha hb)
  rw [uIcc_of_le hab.le] at hc
  have hf : ContinuousOn f (Icc a b) :=
    (show Continuous (fun u : ℝ => Real.sqrt ((u-a)*(b-u))) by fun_prop).continuousOn.mul hc.re
  have hd : DifferentiableAt ℝ f x := by
    have hg' : DifferentiableAt ℝ (fun u : ℝ => (g u).re) x :=
      ((Complex.reCLM.analyticAt _).comp (((hg _ hX).restrictScalars (𝕜:=ℝ)).comp
        (f:=Complex.ofRealCLM) (Complex.ofRealCLM.analyticAt x))).differentiableAt
    exact ((show DifferentiableAt ℝ (fun u : ℝ => (u-a)*(b-u)) x by fun_prop).sqrt
      (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)).ne').mul hg'
  let z (s : ℝ) := (x:ℂ) + s * Complex.I
  have ht : Tendsto z (𝓝[>] 0) (𝓝 (x:ℂ)) := by
    have he : Continuous z := by unfold z; fun_prop
    simpa [z] using (he.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto
  have hk : AnalyticAt ℂ (cutTerm g a b) (x:ℂ) :=
    (analyticAt_const.fun_mul (analyticAt_segmentRoot (segment_slitPlane_real hx))).fun_mul (hg _ hX)
  have hl := (((halfHilbert_slice hV ho ha hb hg _ hX).continuousAt.sub
    hk.continuousAt).re.tendsto.comp ht)
  have hi0 : (cutTerm g a b x).re = 0 := by
    rw [cutTerm, segmentRoot_real (Ioo_subset_Icc_self hx)]
    simp [Complex.mul_re, Complex.mul_im, hr x hx]
  change Tendsto (fun s => (halfHilbert g a b (z s) - cutTerm g a b (z s)).re) (𝓝[>] 0)
    (𝓝 (halfHilbert g a b x - cutTerm g a b x).re) at hl
  rw [Complex.sub_re, hi0, sub_zero, (halfHilbert_eq_real hV hg ha hb hab hr hX).2,
    Complex.ofReal_re] at hl
  have hn := ((abel_principal hx hf hd).const_mul π⁻¹).add hl
  rw [mul_zero,zero_add] at hn
  refine hn.congr' ?_
  filter_upwards [self_mem_nhdsWithin, ht (ho.mem_nhds hX)] with s hs hz
  have hi : 0 < (z s).im := by simpa [z] using (show 0 < s from hs)
  have he : (halfHilbert g a b (z s) - cutTerm g a b (z s)).re =
      π⁻¹ * ∫ u in a..b, f u * (x-u) / ((x-u)^2+s^2) := by
    have hm := Complex.reCLM.intervalIntegral_comp_comm (weighted_segment_integrable hV hg ha hb hi)
    rw [weighted_segment_cauchy hV hg ha hb hab hz hi] at hm
    simp only [Complex.reCLM_apply, Complex.re_ofReal_mul] at hm
    rw [← inv_mul_cancel_left₀ Real.pi_ne_zero
      (halfHilbert g a b (z s) - cutTerm g a b (z s)).re]
    unfold cutTerm segmentRoot
    rw [← hm]
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    simp [f,z,Complex.div_re,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      real_trace hV hg ha hb hab hr (real_segment_mem hV ha hb hu),sq]
  simp only [he, f, mul_sub,sub_add_cancel]

#print axioms principal_chord
end Wigner.Strip.Interior
