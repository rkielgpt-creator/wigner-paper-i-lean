module
public import OvalNearDiskRippleRate
public import PositiveStrip
public import OvalLocalizationDilation
public import OvalVacuumMoments

@[expose] public section

/-! The normalized ripple as a physical Wigner mask. This uses the
positive strip theorem of PR #4 and the Account 5 dilation equivalence. -/
noncomputable section
namespace Wigner.Oval.Ripple
open Set Real Filter Topology Metric Wigner.Fock Wigner.Strip.Chord Wigner.Strip.Interior
open scoped Pointwise

variable {a b : ℝ} {k : ℕ}

def body (a : ℝ) (k : ℕ) := radialBody (radius a k)

theorem mask (ha : 0 < a) (hk : 0 < k) :
    HasRadialMask (body a k) (fun t => (radius a k t).re) := by
  have hp (t : ℝ) : 0 < (radius a k t).re :=
    zero_lt_one.trans_le (radius_bounds ha hk t).1
  refine ⟨fun t => (hp t).le,?_⟩
  intro t x hx
  have he : circleMap 0 x t = (x:ℂ) * circleMap 0 1 t := by simp [circleMap_zero]
  rw [he]
  refine ⟨radius_le_of_mem_radialBody (radius_periodic a k) hp hx, fun h => ?_⟩
  refine ⟨t, x / (radius a k t).re,
    ⟨(div_pos hx (hp t)).le,(div_le_one (hp t)).mpr h⟩,?_⟩
  rw [polarPoint, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ (hp t).ne']

theorem disk_bounds (ha : 0 < a) (hk : 0 < k) :
    closedBall 0 1 ⊆ body a k ∧ body a k ⊆ closedBall 0 (1 + thickness a k) := by
  refine ⟨closedBall_subset_radialBody zero_lt_one (fun t => (radius_bounds ha hk t).1),?_⟩
  rintro _ ⟨t,u,hu,rfl⟩
  obtain ⟨hl,hr⟩ := radius_bounds ha hk t
  have hn := zero_le_one.trans hl
  rw [mem_closedBall,dist_zero_right,polarPoint,norm_mul,norm_mul,
    norm_circleMap_zero,abs_one,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hu.1,Real.norm_of_nonneg hn]
  exact (mul_le_of_le_one_left hn hu.2).trans hr

theorem even_symmetric (a : ℝ) (n : ℕ) :
    ∀ z ∈ body a (2*n), -z ∈ body a (2*n) := by
  rintro _ ⟨t,u,hu,rfl⟩
  refine ⟨t+π,u,hu,?_⟩
  have he : circleMap 0 1 (t+π) = -circleMap 0 1 t := by
    apply Complex.ext <;> simp [circleMap_zero_re,circleMap_zero_im]
  rw [polarPoint,polarPoint,Complex.ofReal_add,radius_half_period a n,he,mul_neg,mul_neg]

/-- A common spectral gap works for every sufficiently high frequency
and every real dilation. The gap may depend on the dilation. -/
theorem eventual_gap (hca : critical < a) :
    ∃ d : ℝ → ℝ, (∀ R, 0 < R → 0 < d R) ∧ ∀ᶠ k in atTop,
      StrictConvex ℝ (body a k) ∧ Convex ℝ (body a k) ∧
      ∃ hK : IsCompact (body a k), ∀ R : ℝ, 0 < R →
        sSup (spectrum ℝ (localization (h := 1) zero_lt_one (hK.smul R))) ≤ 1 - d R ∧
        localizationExcess (h := 1) zero_lt_one (hK.smul R) = 0 := by
  unfold body
  have hc : 0 < critical := half_pos (log_pos (by norm_num))
  obtain ⟨s,hs,hsa⟩ := exists_between hca
  obtain ⟨ε,hε,d,hd,_,hstrip⟩ := positive_strip hs
  refine ⟨fun R => d ((R^2)⁻¹), fun R hR => hd _ (by positivity), ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (stripSize_tendsto_zero (hc.trans hs) hsa).eventually_lt_const hε] with k hk he
  have him (t : ℝ) : (radius a k t).im = 0 := by rw [radius_real,Complex.ofReal_im]
  have hb (z : ℂ) (hz : |z.im| < s) : ‖radius a k z - 1‖ ≤ ε :=
    (radius_bound (hc.trans hca) hk hz.le).trans he.le
  obtain ⟨_,_,_,hsc,hconv,_,hK,hspec⟩ :=
    hstrip (radius a k) (fun z _ => radius_periodic a k z)
      (fun z _ => (radius_analytic a k z).differentiableAt.differentiableWithinAt) him hb
  refine ⟨hsc,hconv,hK,?_⟩
  intro R hR
  have ht : 0 < (R^2)⁻¹ := by positivity
  have hgap := (hspec ht).2.2.2
  have heq := congrArg (fun S : Set ℂ => (algebraMap ℝ ℂ) ⁻¹' S)
    (localization_dilation_spectrum hR hK)
  simp only [spectrum.preimage_algebraMap] at heq
  rw [localizationExcess, heq]
  exact ⟨hgap,max_eq_right (by linarith [hd _ ht])⟩

/-- Every radial description has the same real trace. -/
theorem mask_trace (ha : 0 < a) (hk : 0 < k) {r : ℝ → ℝ}
    (hm : HasRadialMask (body a k) r) (t : ℝ) : (r t : ℂ) = radius a k t := by
  have hp : 0 < (radius a k t).re := zero_lt_one.trans_le (radius_bounds ha hk t).1
  have he (x : ℝ) (hx : 0 < x) : x ≤ r t ↔ x ≤ (radius a k t).re :=
    (hm.2 t x hx).symm.trans ((mask ha hk).2 t x hx)
  have hl := (he _ hp).mpr le_rfl
  have heq := le_antisymm ((he _ (hp.trans_le hl)).mp le_rfl) hl
  rw [heq,radius_real,Complex.ofReal_re]

/-- Analytic continuation on the connected strip forces *every* possible
extension to have the ripple's strip size. -/
theorem extension_eqOn (ha : 0 < a) (hk : 0 < k) (hb : 0 < b) {r : ℝ → ℝ} {f : ℂ → ℂ}
    (hm : HasRadialMask (body a k) r) (hf : AnalyticOnNhd ℂ f {z | |z.im| < b})
    (ht : ∀ t : ℝ, f t = ↑(r t)) : EqOn f (radius a k) {z | |z.im| < b} := by
  have hcv : Convex ℝ {z : ℂ | |z.im| < b} := by
    simp only [abs_lt, ofPred_and]
    exact
      (convex_halfSpace_gt Complex.imLm.isLinear (-b)).inter
        (convex_halfSpace_lt Complex.imLm.isLinear b)
  have hz : (0:ℂ) ∈ {z : ℂ | |z.im| < b} := by simpa
  apply hf.eqOn_of_preconnected_of_frequently_eq
    (fun z _ => radius_analytic a k z) hcv.isPreconnected hz
  have htend : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht'
      exact Complex.ofReal_ne_zero.mpr ht'
  exact htend.frequently (Frequently.of_forall fun t => (ht t).trans (mask_trace ha hk hm t))

#print axioms mask
#print axioms disk_bounds
#print axioms even_symmetric
#print axioms eventual_gap
#print axioms extension_eqOn

end Wigner.Oval.Ripple
