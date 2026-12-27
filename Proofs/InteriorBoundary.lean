module
public import WeightedCauchy
public import InteriorEstimate
public import SegmentBoundary

@[expose] public section
/-! Real boundary of the actual normalized weighted transform in bp:interior. -/
noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Wigner.Fock
open scoped Interval
variable {V : Set ℂ} {g : ℂ → ℂ} {a b x : ℝ} {z : ℂ}

def normalized (g : ℂ → ℂ) (a b : ℝ) (z : ℂ) : ℂ :=
  (π:ℂ)⁻¹ * ∫ u : ℝ in a..b, (↑(Real.sqrt ((u - a) * (b - u))) : ℂ) * g u / (z - u)

def cutTerm (g : ℂ → ℂ) (a b : ℝ) (z : ℂ) := Complex.I * segmentRoot a b z * g z

theorem normalized_deriv (hV : Convex ℝ V) (ho : IsOpen V) (hg : AnalyticOnNhd ℂ g V)
    (ha : (a : ℂ) ∈ V) (hb : (b : ℂ) ∈ V) (hab : a < b) (hz : z ∈ V) (hi : 0 < z.im) :
    1 - deriv (normalized g a b) z = interiorF g a b z + deriv (cutTerm g a b) z := by
  have hH := halfHilbert_slice hV ho ha hb hg
  have hc : AnalyticAt ℂ (cutTerm g a b) z :=
    (analyticAt_const.fun_mul (analyticAt_segmentRoot (segment_slitPlane hi))).fun_mul (hg z hz)
  have hd := ((hH z hz).differentiableAt.hasDerivAt.fun_sub hc.differentiableAt.hasDerivAt)
  have he : normalized g a b =ᶠ[𝓝 z] fun y => halfHilbert g a b y - cutTerm g a b y := by
    filter_upwards [ho.mem_nhds hz, Complex.continuous_im.continuousAt.eventually
      (lt_mem_nhds hi)] with w hw hw'
    rw [normalized, weighted_segment_cauchy hV hg ha hb hab hw hw',
      inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr pi_pos.ne')]
    rfl
  rw [(hd.congr_of_eventuallyEq he).deriv, interiorF]
  ring

theorem interior_limit (hV : Convex ℝ V) (ho : IsOpen V) (hg : AnalyticOnNhd ℂ g V)
    (ha : (a : ℂ) ∈ V) (hb : (b : ℂ) ∈ V)
    (hr : ∀ y ∈ Ioo a b, (g y).im = 0) (hx : x ∈ Ioo a b) :
    Tendsto (fun z => (1 - deriv (normalized g a b) z).re)
      (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (interiorF g a b x).re) := by
  have hab := hx.1.trans hx.2
  have hX : (x:ℂ) ∈ V :=
    real_segment_mem hV ha hb (by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hx)
  have hc : AnalyticAt ℂ (cutTerm g a b) (x:ℂ) :=
    (analyticAt_const.fun_mul (analyticAt_segmentRoot (segment_slitPlane_real hx))).fun_mul (hg _ hX)
  have he : (deriv (cutTerm g a b) (x:ℂ)).re = 0 := by
    have h0 : (fun t : ℝ => (cutTerm g a b t).re) =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      rw [cutTerm, segmentRoot_real (Ioo_subset_Icc_self ht)]
      simp [Complex.mul_re, Complex.mul_im, hr t ht]
    exact hc.differentiableAt.hasDerivAt.real_of_complex.unique
      ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq h0)
  have hf : ContinuousAt (interiorF g a b) (x:ℂ) :=
    continuousAt_const.sub ((halfHilbert_slice hV ho ha hb hg _ hX).deriv.continuousAt)
  have ht : Tendsto (fun z => (interiorF g a b z + deriv (cutTerm g a b) z).re) (𝓝 (x:ℂ))
      (𝓝 (interiorF g a b (x:ℂ) + deriv (cutTerm g a b) (x:ℂ)).re) :=
    (hf.add hc.deriv.continuousAt).re.tendsto
  rw [Complex.add_re, he, add_zero] at ht
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hX)] with z hi hz
  exact congrArg Complex.re (normalized_deriv hV ho hg ha hb hab hz hi).symm

#print axioms normalized_deriv
#print axioms interior_limit
end Wigner.Strip.Interior
