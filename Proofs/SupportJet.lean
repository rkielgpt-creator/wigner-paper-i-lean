module
public import OvalAngle
public import OvalProjectionGeometry

@[expose] public section

/-!
# The supporting point and the derivative of the projection gap
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's exponential.tex 267-273 (blob 3d4f36a2), using Account 5's
`OvalAngle` and `OvalProjectionGeometry` definitions and theorems.

We prove the support differentiation step for every nonempty compact strictly
convex planar set. Compactness and uniqueness give continuity of the support
point. The two maximizing inequalities then trap the difference quotient
between the quotients for two fixed points of the body.
-/

noncomputable section
namespace Wigner.Fock

open Real Set Filter Topology Wigner.Oval

variable {K : Set ℂ} {z : ℂ} {θ ρ η : ℝ}

/-- A contact with the upper support line, unique for a strictly convex body. -/
def ovalSupport (K : Set ℂ) (θ : ℝ) : ℂ :=
  Classical.epsilon fun x => x ∈ K ∧ lineProjection θ x = projectionUpper K θ

theorem ovalSupport_spec (hK : IsCompact K) (hne : K.Nonempty) (θ : ℝ) :
    ovalSupport K θ ∈ K ∧ lineProjection θ (ovalSupport K θ) = projectionUpper K θ := by
  have hc : Continuous (lineProjection θ) := by unfold lineProjection; fun_prop
  exact Classical.epsilon_spec ((hK.image hc).sSup_mem (hne.image _))

theorem ovalSupport_unique (hK : IsCompact K) (hne : K.Nonempty)
    (hs : StrictConvex ℝ K) (hz : z ∈ K) (he : lineProjection θ z = projectionUpper K θ) :
    ovalSupport K θ = z := by
  obtain ⟨hx,hx'⟩ := ovalSupport_spec hK hne θ
  by_contra hne'
  have hi := hs hx hz hne' (show (0:ℝ) < 1/2 by norm_num)
    (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  have hlt := (projection_interior (projection_interval hK hs.convex hne θ) hi).2
  simp only [lineProjection, Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul] at hlt he hx'
  linarith

/-- The graph in `ℝ × K` is the equality locus of the projection and its
maximum. Its second factor is compact, so the selector is continuous. -/
theorem ovalSupport_continuous (hK : IsCompact K) (hne : K.Nonempty)
    (hs : StrictConvex ℝ K) : Continuous (ovalSupport K) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let X : ℝ → K := fun t => ⟨ovalSupport K t, (ovalSupport_spec hK hne t).1⟩
  have hg : Function.graph X =
      {p : ℝ × K | lineProjection p.1 p.2 = projectionUpper K p.1} := by
    ext ⟨t,x⟩
    rw [Function.mem_graph, mem_ofPred_eq]
    constructor
    · rintro rfl
      exact (ovalSupport_spec hK hne t).2
    · intro he
      exact Subtype.ext (ovalSupport_unique hK hne hs x.property he)
  have hc : Continuous X := by
    apply continuous_of_isClosed_graph
    rw [hg]
    exact isClosed_eq (by unfold lineProjection; fun_prop)
      ((projection_regular hK).2.1.comp continuous_fst)
  exact continuous_subtypeVal.comp hc

private theorem support_slope_bounds (hK : IsCompact K) (hne : K.Nonempty) (θ t : ℝ) :
    slope (projectionUpper K) θ t ∈ uIcc
      (slope (fun a => lineProjection a (ovalSupport K θ)) θ t)
      (slope (fun a => lineProjection a (ovalSupport K t)) θ t) := by
  have hmax (a b : ℝ) : lineProjection a (ovalSupport K b) ≤ projectionUpper K a := by
    have hc : Continuous (lineProjection a) := by unfold lineProjection; fun_prop
    exact le_csSup (hK.image hc).bddAbove (mem_image_of_mem _ (ovalSupport_spec hK hne b).1)
  rw [slope_def_field, slope_def_field, slope_def_field, (ovalSupport_spec hK hne θ).2,
    (ovalSupport_spec hK hne t).2, mem_uIcc]
  have hl := sub_le_sub_left (hmax θ t) (projectionUpper K t)
  have hr := sub_le_sub_right (hmax t θ) (projectionUpper K θ)
  rcases le_or_gt 0 (t - θ) with h | h
  · exact Or.inl ⟨div_le_div_of_nonneg_right hr h, div_le_div_of_nonneg_right hl h⟩
  · simp only [div_eq_mul_inv]
    exact Or.inr ⟨mul_le_mul_of_nonpos_right hl (inv_nonpos.mpr h.le),
      mul_le_mul_of_nonpos_right hr (inv_nonpos.mpr h.le)⟩

private theorem tendsto_projection_slope {x : ℝ → ℂ} (hc : Continuous x) (θ : ℝ) :
    Tendsto (fun t => slope (fun a => lineProjection a (x t)) θ t)
      (𝓝[≠] θ) (𝓝 (lineProjection (θ + π/2) (x θ))) := by
  have hx : Tendsto x (𝓝[≠] θ) (𝓝 (x θ)) := hc.continuousAt.continuousWithinAt
  have hre := (Complex.continuous_re.tendsto (x θ)).comp hx
  have him := (Complex.continuous_im.tendsto (x θ)).comp hx
  rw [lineProjection, cos_add_pi_div_two, sin_add_pi_div_two]
  refine ((hre.mul (Real.hasDerivAt_cos θ).tendsto_slope).add
    (him.mul (Real.hasDerivAt_sin θ).tendsto_slope)).congr ?_
  intro t
  simp only [Function.comp_apply, slope_def_field, lineProjection]
  ring

/-- Differentiating the maximum needs only continuity of the maximizing
point, even if that point has no derivative with respect to the angle. -/
theorem ovalProjectionUpper_hasDerivAt (hK : IsCompact K) (hne : K.Nonempty)
    (hs : StrictConvex ℝ K) (θ : ℝ) :
    HasDerivAt (projectionUpper K) (lineProjection (θ + π/2) (ovalSupport K θ)) θ := by
  have h₁ := tendsto_projection_slope (continuous_const (y := ovalSupport K θ)) θ
  have h₂ := tendsto_projection_slope (ovalSupport_continuous hK hne hs) θ
  have hmin := h₁.min h₂
  have hmax := h₁.max h₂
  rw [min_self] at hmin
  rw [max_self] at hmax
  exact hasDerivAt_iff_tendsto_slope.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le hmin hmax
      (fun t => (support_slope_bounds hK hne θ t).1)
      (fun t => (support_slope_bounds hK hne θ t).2))

/-- The contact point in the moving orthonormal frame has coordinates
given by the support value and its angular derivative. -/
theorem ovalSupport_eq_ray (hK : IsCompact K) (hne : K.Nonempty)
    (hs : StrictConvex ℝ K) (θ : ℝ) :
    ovalSupport K θ = ray θ (projectionUpper K θ) (deriv (projectionUpper K) θ) := by
  rw [(ovalProjectionUpper_hasDerivAt hK hne hs θ).deriv, ← (ovalSupport_spec hK hne θ).2]
  apply Complex.ext
  · simp only [ray, coordinate, lineProjection, cos_add_pi_div_two, sin_add_pi_div_two,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, circleMap_zero_re, circleMap_zero_im]
    linear_combination -(ovalSupport K θ).re * Real.cos_sq_add_sin_sq θ
  · simp only [ray, coordinate, lineProjection, cos_add_pi_div_two, sin_add_pi_div_two,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, circleMap_zero_re, circleMap_zero_im]
    linear_combination -(ovalSupport K θ).im * Real.cos_sq_add_sin_sq θ

theorem ovalGap_hasDerivAt (hK : IsCompact K) (hne : K.Nonempty)
    (hs : StrictConvex ℝ K) (z : ℂ) (θ : ℝ) :
    HasDerivAt (ovalGap K z) (lineProjection (θ + π/2) (z - ovalSupport K θ)) θ := by
  have hp : HasDerivAt (fun a => lineProjection a z) (lineProjection (θ + π/2) z) θ :=
    hasDerivAt_iff_tendsto_slope.mpr (tendsto_projection_slope (continuous_const (y := z)) θ)
  have he : lineProjection (θ + π/2) (z - ovalSupport K θ) =
      lineProjection (θ + π/2) z - lineProjection (θ + π/2) (ovalSupport K θ) := by
    simp only [lineProjection, Complex.sub_re, Complex.sub_im]
    ring
  rw [he]
  exact hp.sub (ovalProjectionUpper_hasDerivAt hK hne hs θ)

theorem ovalGap_continuous_deriv (hK : IsCompact K) (hne : K.Nonempty)
    (hs : StrictConvex ℝ K) (z : ℂ) : Continuous (deriv (ovalGap K z)) := by
  rw [show deriv (ovalGap K z) = fun θ => lineProjection (θ + π/2) (z - ovalSupport K θ)
    from funext fun θ => (ovalGap_hasDerivAt hK hne hs z θ).deriv]
  have hc := ovalSupport_continuous hK hne hs
  unfold lineProjection
  fun_prop

theorem ovalGap_contDiff (hK : IsCompact K) (hne : K.Nonempty)
    (hs : StrictConvex ℝ K) (z : ℂ) : ContDiff ℝ 1 (ovalGap K z) :=
  contDiff_one_iff_deriv.mpr ⟨fun θ => (ovalGap_hasDerivAt hK hne hs z θ).differentiableAt,
    ovalGap_continuous_deriv hK hne hs z⟩

theorem ovalGap_eq_lineProjection (hK : IsCompact K) (hne : K.Nonempty)
    (z : ℂ) (θ : ℝ) : ovalGap K z θ = lineProjection θ (z - ovalSupport K θ) := by
  change lineProjection θ z - projectionUpper K θ = _
  rw [← (ovalSupport_spec hK hne θ).2]
  simp only [lineProjection, Complex.sub_re, Complex.sub_im]
  ring

/-- Pythagoras in the frame of the supporting line. -/
theorem ovalGap_sq_add_deriv_sq (hK : IsCompact K) (hne : K.Nonempty)
    (hs : StrictConvex ℝ K) (z : ℂ) (θ : ℝ) :
    ovalGap K z θ ^ 2 + deriv (ovalGap K z) θ ^ 2 = ‖z - ovalSupport K θ‖ ^ 2 := by
  rw [ovalGap_eq_lineProjection hK hne z θ, (ovalGap_hasDerivAt hK hne hs z θ).deriv,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [lineProjection, cos_add_pi_div_two, sin_add_pi_div_two]
  linear_combination ((z - ovalSupport K θ).re ^ 2 + (z - ovalSupport K θ).im ^ 2) *
    Real.cos_sq_add_sin_sq θ

/-- On a thin exterior strip the transverse component controls the angle
derivative. No smallness condition on the strip is needed for this version. -/
theorem ovalGap_transverse_sqrt (hK : IsCompact K) (hne : K.Nonempty)
    (hs : StrictConvex ℝ K) (hρ : 0 < ρ) (hz : ρ ≤ Metric.infDist z K)
    (hu : 0 < ovalGap K z θ) (hsmall : ovalGap K z θ < 2*η) :
    √(ρ^2 - 4*η^2) ≤ |deriv (ovalGap K z) θ| := by
  have hd : ρ ≤ ‖z - ovalSupport K θ‖ := by
    rw [← dist_eq_norm]
    exact hz.trans (Metric.infDist_le_dist_of_mem (ovalSupport_spec hK hne θ).1)
  have hd' := pow_le_pow_left₀ hρ.le hd 2
  rw [← ovalGap_sq_add_deriv_sq hK hne hs z θ] at hd'
  apply Real.sqrt_le_iff.mpr
  refine ⟨abs_nonneg _, ?_⟩
  rw [sq_abs]
  linarith [pow_le_pow_left₀ hu.le hsmall.le 2]

/-- Uniform transversality for a strip of half-width at most `ρ / 4`. -/
theorem ovalGap_transverse (hK : IsCompact K) (hne : K.Nonempty)
    (hs : StrictConvex ℝ K) (hρ : 0 < ρ) (hz : ρ ≤ Metric.infDist z K)
    (hη : 4*η ≤ ρ) (hu : 0 < ovalGap K z θ) (hsmall : ovalGap K z θ < 2*η) :
    ρ/2 ≤ |deriv (ovalGap K z) θ| := by
  have hsq : (ρ/2)^2 ≤ ρ^2 - 4*η^2 := by
    have hη' : 0 ≤ 4*η := by linarith
    linarith [pow_le_pow_left₀ hη' hη 2, sq_nonneg ρ]
  exact ((Real.le_sqrt (by positivity) ((sq_nonneg _).trans hsq)).mpr hsq).trans
    (ovalGap_transverse_sqrt hK hne hs hρ hz hu hsmall)

#print axioms ovalSupport_spec
#print axioms ovalSupport_unique
#print axioms ovalSupport_continuous
#print axioms ovalProjectionUpper_hasDerivAt
#print axioms ovalSupport_eq_ray
#print axioms ovalGap_hasDerivAt
#print axioms ovalGap_continuous_deriv
#print axioms ovalGap_contDiff
#print axioms ovalGap_eq_lineProjection
#print axioms ovalGap_sq_add_deriv_sq
#print axioms ovalGap_transverse_sqrt
#print axioms ovalGap_transverse

end Wigner.Fock
