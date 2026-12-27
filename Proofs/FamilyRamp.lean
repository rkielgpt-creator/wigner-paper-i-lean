module
public import InteriorRamp
public import ChordMass

@[expose] public section

/-!
Uniform absolute bounds for the real-angle Abel integrals.
The chart and endpoints may vary with direction. All constants below use
only R, δ and ε, and the test enters by its L¹ and local supremum bounds.
-/

noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Metric Wigner.Fock
open scoped Interval

/-- A real projection with common segment and Cauchy collars. -/
structure RampChart (R δ ε : ℝ) (V W : Set ℂ) (K : Set ℂ) (t a b : ℝ) (g : ℂ → ℂ) : Prop where
  radius : 0 < R
  width : 0 < δ
  error : 0 ≤ ε
  convex : Convex ℝ V
  opened : IsOpen V
  inner : ∀ y ∈ Icc (-R) R, closedBall (y : ℂ) (3 * δ) ⊆ V
  outer : ∀ z ∈ V, closedBall z δ ⊆ W
  left : -R ≤ a
  order : a < b
  right : b ≤ R
  analytic : AnalyticOnNhd ℂ g W
  close : ∀ z ∈ W, ‖g z - 1‖ ≤ ε
  real : ∀ y ∈ Ioo a b, (g y).im = 0
  chord : chordSlice K t =ᵐ[volume] (Ioc a b).indicator (fun u : ℝ =>
    2 * (↑(Real.sqrt ((u - a) * (b - u))) : ℂ) * g u)

/-- Bound on the four regular factors in the horizontal rectangle. -/
def rampFactorBound (R δ ε : ℝ) : ℝ :=
  ((δ + (2 * R + 2 * δ)) * ε + R ^ 2 / π * (ε / δ * 2)) / δ +
    (ε + 1) + ε / δ + (2 * R + 2 * δ)

/-- Integrated bound in the rectangle, with its endpoint singularities. -/
def rampNearBound (R δ ε : ℝ) : ℝ :=
  let M := rampFactorBound R δ ε
  let L := 2 * R + 2 * δ
  L * (M + M * M) + M * (L + 4 * Real.sqrt (2 * R) * Real.sqrt L)

/-- Pointwise bound outside the rectangle. -/
def rampFarBound (R δ ε : ℝ) : ℝ :=
  1 + π⁻¹ * (2 * R * (ε + 1) / δ ^ 2) * (2 * R)

variable {R δ ε t a b s x : ℝ} {V W K : Set ℂ} {g : ℂ → ℂ}
namespace RampChart

variable (h : RampChart R δ ε V W K t a b g)
include h

lemma mem_segment {y : ℝ} (hy : y ∈ Icc a b) : (y : ℂ) ∈ V := by
  have hd := h.width
  exact h.inner y (Icc_subset_Icc h.left h.right hy) (mem_closedBall_self (by positivity))

lemma sub : V ⊆ W := fun z hz => h.outer z hz (mem_closedBall_self h.width.le)

lemma bound_g {z : ℂ} (hz : z ∈ V) : ‖g z‖ ≤ ε + 1 := by
  calc
    ‖g z‖ = ‖(g z - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖g z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_one]; exact add_le_add (h.close z (h.sub hz)) le_rfl

private lemma horizontal_ball (hx : x ∈ Icc (-R - δ) (R + δ)) (hs : s ∈ Icc 0 δ) :
    closedBall ((x : ℂ) + s * Complex.I) δ ⊆ V := by
  have hR := h.radius
  have hd := h.width
  let y := projIcc (-R) R (by linarith) x
  have hxy : |x - y.val| ≤ δ := by
    rw [abs_le]
    have he : y.val = max (-R) (min R x) := coe_projIcc _ _ _ _
    constructor
    · have hle : y.val ≤ x + δ := by
        rw [he]
        exact max_le (by linarith [hx.1]) ((min_le_right _ _).trans (by linarith))
      linarith
    · have hle : x - δ ≤ y.val := by
        rw [he]
        exact le_trans (le_min (by linarith [hx.2]) (by linarith)) (le_max_right _ _)
      linarith
  apply Subset.trans _ (h.inner y.val y.property)
  apply Metric.closedBall_subset_closedBall'
  have hu := dist_triangle ((x : ℂ) + s * Complex.I) (x : ℂ) (y.val : ℂ)
  rw [dist_eq_norm _ (x : ℂ), add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hs.1, dist_eq_norm (x : ℂ) _, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hu
  linarith [hs.2]

/-- Uniform analytic control without differentiating the angle-dependent
endpoints. In particular no angular smoothness is used in this bound. -/
theorem factor_bounds (hx : x ∈ Icc (-R - δ) (R + δ)) (hs : s ∈ Icc 0 δ) :
    let z := (x : ℂ) + s * Complex.I
    let M := rampFactorBound R δ ε
    z ∈ V ∧ ‖interiorF g a b z‖ ≤ M ∧ ‖g z‖ ≤ M ∧
      ‖deriv g z‖ ≤ M ∧ ‖segmentRoot a b z‖ ≤ M := by
  intro z M
  have hR := h.radius
  have hd := h.width
  have he := h.error
  have hb := h.horizontal_ball hx hs
  have hz : z ∈ V := hb (mem_closedBall_self hd.le)
  have hag : ‖(a : ℂ)‖ ≤ R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨h.left, h.order.le.trans h.right⟩
  have hbg : ‖(b : ℂ)‖ ≤ R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨h.left.trans h.order.le, h.right⟩
  have hzg : ‖z‖ ≤ R + 2 * δ := by
    have hxx : |x| ≤ R + δ := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    refine (norm_add_le (x : ℂ) ((s : ℂ) * Complex.I)).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg hs.1]
    linarith [hs.2]
  let L := 2 * R + 2 * δ
  have hm : ‖z - ((a : ℂ) + b) / 2‖ ≤ L := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, Complex.norm_ofNat]
    unfold L
    linarith [norm_add_le (a : ℂ) (b : ℂ)]
  have hl : ‖(((b : ℂ) - a) / 2) ^ 2 / (π : ℂ)‖ ≤ R ^ 2 / π := by
    rw [norm_div, norm_pow, norm_div, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    exact pow_le_pow_left₀ (by positivity) (by linarith [norm_sub_le (b : ℂ) (a : ℂ)]) 2
  have H := interiorF_bound h.convex h.opened (h.mem_segment (left_mem_Icc.mpr h.order.le))
    (h.mem_segment (right_mem_Icc.mpr h.order.le)) h.analytic h.close hd h.outer hb
  have hF : ‖interiorF g a b z‖ ≤ ((δ + L) * ε + R ^ 2 / π * (ε / δ * 2)) / δ :=
    H.trans (div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl hm) he)
      (mul_le_mul_of_nonneg_right hl (by positivity))) hd.le)
  have hsqrt : ‖segmentRoot a b z‖ ≤ L := by
    rw [norm_segmentRoot, ← Real.sqrt_mul (norm_nonneg _), Real.sqrt_le_iff, sq]
    have hp : ‖z - a‖ ≤ L := (norm_sub_le _ _).trans (by unfold L; linarith)
    have hq : ‖z - b‖ ≤ L := (norm_sub_le _ _).trans (by unfold L; linarith)
    have hL := (norm_nonneg _).trans hp
    exact ⟨hL, mul_le_mul hp hq (norm_nonneg _) hL⟩
  have hG := h.bound_g hz
  have hD := first_estimate h.analytic h.close hd (h.outer z hz)
  unfold M rampFactorBound
  unfold L at hF hsqrt
  refine ⟨hz, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [hF, hG, hD, hsqrt, norm_nonneg (interiorF g a b z), norm_nonneg (g z),
      norm_nonneg (deriv g z), norm_nonneg (segmentRoot a b z)]

#print axioms factor_bounds

lemma normalized_near (hs : s ∈ Ioc 0 δ) :
    (∫ x : ℝ in (-R - δ)..(R + δ),
      ‖1 - deriv (normalized g a b) (x + s * Complex.I)‖) ≤ rampNearBound R δ ε := by
  have hR := h.radius
  have hd := h.width
  have he := h.error
  have hab := h.order
  have ha := h.mem_segment (left_mem_Icc.mpr hab.le)
  have hb := h.mem_segment (right_mem_Icc.mpr hab.le)
  have H (x : ℝ) (hx : x ∈ Icc (-R - δ) (R + δ)) :=
    h.factor_bounds hx (Ioc_subset_Icc_self hs)
  have hh := integral_norm_normalized_deriv_le h.convex h.opened (h.analytic.mono h.sub)
    ha hb hab (show -R - δ ≤ R + δ by linarith) hs.1
    (fun x hx => (H x hx).1) (fun x hx => (H x hx).2.1) (fun x hx => (H x hx).2.2.1)
    (fun x hx => (H x hx).2.2.2.1) (fun x hx => (H x hx).2.2.2.2)
  refine hh.trans ?_
  rw [show R + δ - (-R - δ) = 2 * R + 2 * δ by ring]
  have hM : 0 ≤ rampFactorBound R δ ε := by unfold rampFactorBound; positivity
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by linarith [h.left, h.right] : b - a ≤ 2 * R))
      (by norm_num : (0 : ℝ) ≤ 4)) (Real.sqrt_nonneg _))) hM)

lemma normalized_far (hs : 0 < s) (hx : x ∉ Ioc (-R - δ) (R + δ)) :
    ‖1 - deriv (normalized g a b) ((x : ℂ) + s * Complex.I)‖ ≤ rampFarBound R δ ε := by
  have hR := h.radius
  have hd := h.width
  have he := h.error
  have hab := h.order
  have ha := h.mem_segment (left_mem_Icc.mpr hab.le)
  have hb := h.mem_segment (right_mem_Icc.mpr hab.le)
  let z := (x : ℂ) + s * Complex.I
  have hz : 0 < z.im := by simpa [z] using hs
  have H := normalized_kernel_deriv h.convex (h.analytic.mono h.sub) ha hb hz
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, H.2.deriv]
  unfold rampFarBound
  apply add_le_add le_rfl
  have hbnd : |b - a| ≤ 2 * R := by
    rw [abs_of_pos (sub_pos.mpr hab)]
    linarith [h.left, h.right]
  apply le_trans _ (mul_le_mul_of_nonneg_left hbnd (by positivity))
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro u hu
  rw [uIoc_of_le hab.le] at hu
  have hu' := Ioc_subset_Icc_self hu
  have hweight : Real.sqrt ((u - a) * (b - u)) ≤ 2 * R := by
    rw [Real.sqrt_le_iff, sq]
    exact ⟨by positivity, mul_le_mul (by linarith [h.left, h.right, hu'.2])
      (by linarith [h.left, h.right, hu'.1]) (sub_nonneg.mpr hu'.2) (by positivity)⟩
  have hgap : δ ≤ ‖z - u‖ := by
    have hj : δ ≤ |x - u| := by
      by_cases hxl : -R - δ < x
      · have hxr : R + δ < x := lt_of_not_ge fun hxr => hx ⟨hxl,hxr⟩
        exact (show δ ≤ x - u by linarith [h.right, hu'.2]).trans (le_abs_self _)
      · exact (show δ ≤ -(x - u) by linarith [h.left, hu'.1]).trans (neg_le_abs _)
    apply le_trans _ (Complex.abs_re_le_norm (z - u))
    simpa [z] using hj
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg pi_pos.le, norm_div,
    norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hg := h.bound_g (h.mem_segment hu')
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (div_le_div_of_nonneg_right
    (mul_le_mul hweight hg (norm_nonneg _) (by positivity)) (by positivity)).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ hd.le hgap 2)

lemma normalized_continuous (hs : 0 < s) :
    Continuous (fun x : ℝ => 1 - deriv (normalized g a b) (x + s * Complex.I)) := by
  have ha := h.mem_segment (left_mem_Icc.mpr h.order.le)
  have hb := h.mem_segment (right_mem_Icc.mpr h.order.le)
  have hhol : DifferentiableOn ℂ (normalized g a b) {z : ℂ | 0 < z.im} :=
    fun _ hz => (normalized_kernel_deriv h.convex (h.analytic.mono h.sub) ha hb hz).2
      |>.differentiableAt.differentiableWithinAt
  apply continuous_const.sub
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hz : 0 < ((x : ℂ) + s * Complex.I).im := by simpa using hs
  have H := hhol.analyticAt (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz))
  exact H.deriv.continuousAt.comp (f := fun y : ℝ => y + s * Complex.I) (by fun_prop)

/-- Absolute whole-line bound for the regularized complement against any
integrable test that is bounded on the common rectangle's real projection. -/
theorem test_bound (hs : s ∈ Ioc 0 δ) {φ : ℝ → ℂ} (hφ : Integrable φ)
    {B : ℝ} (hB : 0 ≤ B) (hlocal : ∀ x ∈ Ioc (-R - δ) (R + δ), ‖φ x‖ ≤ B) :
    Integrable (fun x => (1 - (2 : ℂ)⁻¹ * chordRamp s K t x) * φ x) ∧
    (∫ x : ℝ, ‖(1 - (2 : ℂ)⁻¹ * chordRamp s K t x) * φ x‖) ≤
      rampFarBound R δ ε * (∫ x, ‖φ x‖) + B * rampNearBound R δ ε := by
  let D (x : ℝ) := 1 - deriv (normalized g a b) (x + s * Complex.I)
  let A (x : ℝ) := 1 - (2 : ℂ)⁻¹ * chordRamp s K t x
  let J := Ioc (-R - δ) (R + δ)
  let F (x : ℝ) := rampFarBound R δ ε * ‖φ x‖
  let G (x : ℝ) := J.indicator (fun y => B * ‖D y‖) x
  have hR := h.radius
  have hd := h.width
  have he := h.error
  have hfar : 0 ≤ rampFarBound R δ ε := by unfold rampFarBound; positivity
  have hab := h.order
  have ha := h.mem_segment (left_mem_Icc.mpr hab.le)
  have hb := h.mem_segment (right_mem_Icc.mpr hab.le)
  have hD : Continuous D := h.normalized_continuous hs.1
  have heq (x : ℝ) : A x = ↑(D x).re :=
    chordRamp_eq_normalized h.convex (h.analytic.mono h.sub) ha hb hab h.real h.chord hs.1 x
  have hA : Continuous A := by
    simp_rw [show A = fun x => ↑(D x).re from funext heq]
    exact Complex.continuous_ofReal.comp (Complex.continuous_re.comp hD)
  have hF : Integrable F := hφ.norm.const_mul _
  have hlr : -R - δ ≤ R + δ := by linarith
  have hG : Integrable G := (integrable_indicator_iff measurableSet_Ioc).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).mp
      ((hD.norm.intervalIntegrable _ _).const_mul _))
  have hu (x : ℝ) : ‖A x * φ x‖ ≤ F x + G x := by
    rw [norm_mul, heq, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (norm_nonneg _)).trans ?_
    by_cases hx : x ∈ J
    · apply le_add_of_nonneg_of_le (show 0 ≤ F x by unfold F; positivity)
      unfold G
      rw [indicator_of_mem hx, mul_comm]
      exact mul_le_mul_of_nonneg_right (hlocal x hx) (norm_nonneg _)
    · unfold G
      rw [indicator_of_notMem hx, add_zero]
      exact mul_le_mul_of_nonneg_right (h.normalized_far hs.1 hx) (norm_nonneg _)
  have hi : Integrable (fun x => A x * φ x) := (hF.add hG).mono'
    (hA.aestronglyMeasurable.mul hφ.aestronglyMeasurable) (Eventually.of_forall hu)
  refine ⟨hi, (integral_mono hi.norm (hF.add hG) hu).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hF hG]
  unfold F G J
  rw [integral_const_mul, integral_indicator measurableSet_Ioc, integral_const_mul,
    ← intervalIntegral.integral_of_le hlr]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.normalized_near hs) hB)

#print axioms test_bound

end RampChart

open scoped SchwartzMap

/-- Uniform in every real rotation. The pointwise supremum estimate is for
the Radon representative, before taking the wave product up to null sets. -/
theorem wigner_slice_family {h : ℝ} (hh : 0 < h) (f k : 𝓢(ℝ, ℂ)) :
    let P := radonSlice (wignerLp h (f.toLp 2) (k.toLp 2))
    ∃ A B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, Integrable (P t) ∧
      (∫ x, ‖P t x‖) ≤ A ∧ ∀ x, ‖P t x‖ ≤ B := by
  intro P
  obtain ⟨C,hC⟩ := wigner_ray_weight hh f k 1
  let j (p : ℝ) := (1 + p ^ 2)⁻¹
  have hj : Integrable j := integrable_inv_one_add_sq
  let B := C * ∫ p, j p
  have hp (t x : ℝ) : ‖P t x‖ ≤ B * j x := by
    have hb (p : ℝ) : ‖wignerLp h (f.toLp 2) (k.toLp 2) (ray t x p)‖ ≤ C * (j x * j p) := by
      simpa only [j, pow_one] using hC t x p
    refine (norm_integral_le_of_norm_le ((hj.const_mul (j x)).const_mul C)
      (Eventually.of_forall hb)).trans ?_
    rw [integral_const_mul, integral_const_mul]
    unfold B
    exact le_of_eq (by ring)
  have hB : 0 ≤ B := by
    have h0 := (norm_nonneg _).trans (hp 0 0)
    simpa [j] using h0
  refine ⟨B * (∫ p, j p), B, hB, ?_⟩
  intro t
  have hi : Integrable (P t) := radonSlice_integrable (plane_wigner_integrable hh f k) t
  refine ⟨hi, ?_, ?_⟩
  · rw [← integral_const_mul]
    exact integral_mono hi.norm (hj.const_mul B) (hp t)
  · intro x
    exact (hp t x).trans (mul_le_of_le_one_right hB
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))))

/-- A single bound for the absolute line integral of the physical response.
The constant is chosen before the angle, chart, mask, endpoints, analytic
factor and height. Only the three numerical bounds remain fixed. -/
theorem rotated_chordRamp_family (R δ ε : ℝ) {h : ℝ} (hh : 0 < h) (f k : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, ∀ {V W K : Set ℂ} {t a b : ℝ} {g : ℂ → ℂ},
      RampChart R δ ε V W K t a b g → ∀ s ∈ Ioc 0 δ,
        Integrable (fun x => (1 - (2 : ℂ)⁻¹ * chordRamp s K t x) * rotatedProduct hh t f k x) ∧
        (∫ x, ‖(1 - (2 : ℂ)⁻¹ * chordRamp s K t x) * rotatedProduct hh t f k x‖) ≤ C := by
  obtain ⟨A,B,hB,hP⟩ := wigner_slice_family hh f k
  refine ⟨rampFarBound R δ ε * A + B * rampNearBound R δ ε, ?_⟩
  intro V W K t a b g hc s hs
  obtain ⟨hi, hA, hloc⟩ := hP t
  obtain ⟨ht,ht'⟩ := hc.test_bound hs hi hB (fun x _ => hloc x)
  let P := radonSlice (wignerLp h (f.toLp 2) (k.toLp 2))
  have he : P t =ᵐ[volume] rotatedProduct hh t f k := rotated_marginal hh t f k
  constructor
  · apply ht.congr
    filter_upwards [he] with x hx
    exact congrArg (fun z => (1 - (2 : ℂ)⁻¹ * chordRamp s K t x) * z) hx
  · have hR := hc.radius
    have hd := hc.width
    have hε := hc.error
    have hfar : 0 ≤ rampFarBound R δ ε := by unfold rampFarBound; positivity
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (ht'.trans
      (add_le_add (mul_le_mul_of_nonneg_left hA hfar) le_rfl))
    filter_upwards [he] with x hx
    exact congrArg (fun z => ‖(1 - (2 : ℂ)⁻¹ * chordRamp s K t x) * z‖) hx.symm

#print axioms RampChart.normalized_far
#print axioms wigner_slice_family
#print axioms rotated_chordRamp_family

end Wigner.Strip.Interior
