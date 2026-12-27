module
public import ExteriorRadonLocal
public import CoherentGlobalError

@[expose] public section

/-!
Physical splitting in bp:globaldecomp for moving projection intervals.
The Fourier transform of the Schwartz cross Wigner test is integrable.
Consequently the complementary ramp pairing identifies the actual rotated
wave product on almost every line. The estimates before averaging hold on
every line, including the singular exterior part.
-/

noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Wigner.Fock Wigner.Strip.Interior
open scoped SchwartzMap ComplexConjugate

variable {K : Set ℂ} {R δ ε : ℝ} {l u : ℝ → ℝ} {G : ℝ → ℂ → ℂ}
    (hk : IsCompact K)
    (hc : ∀ t, ∃ V W, SegmentRampChart R δ ε V W K t (l t) (u t) (G t))
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t))

include hk hc hp in
/-- The unsplit line response at the original physical rotation, with
absolute integrability for every line and the integrated angular identity. -/
theorem segment_angular_response {h : ℝ} (hh : 0 < h) (f k : 𝓢(ℝ, ℂ)) :
    let P := fun t x => lineResponse K t (l t) (u t) (G t) x * rotatedProduct hh t f k x
    (∀ t, Integrable (P t)) ∧
      IntegrableOn (fun t => ∫ x, P t x) (Ioo (-π) π) ∧
      (2 * (π:ℂ))⁻¹ * (∫ t in Ioo (-π) π, ∫ x, P t x) =
        inner ℂ (k.toLp 2) (f.toLp 2 (volume : Measure ℝ)) -
        inner ℂ (k.toLp 2) (localization hh hk (f.toLp 2)) := by
  intro P
  let φ := wignerLp h (f.toLp 2) (k.toLp 2)
  have hi : Integrable φ := plane_wigner_integrable hh f k
  have hcont : Continuous φ := wignerLp_continuous hh _ _
  have hf := plane_fourier_wigner_integrable hh f k
  obtain ⟨_,B,hB,hP⟩ := wigner_slice_family hh f k
  let L := fun t x => lineResponse K t (l t) (u t) (G t) x * radonSlice φ t x
  have he (t : ℝ) : L t =ᵐ[volume] P t := by
    have hr : radonSlice φ t =ᵐ[volume] rotatedProduct hh t f k := rotated_marginal hh t f k
    filter_upwards [hr] with x hx
    exact congrArg (fun z => lineResponse K t (l t) (u t) (G t) x * z) hx
  constructor
  · intro t
    obtain ⟨_,_,ht⟩ := hc t
    exact (ht.response_test_bound hk (hp t) (hP t).1 hB (hP t).2.2).1.congr (he t)
  have ha : Integrable (K.indicator fun _ => (1:ℂ)) :=
    (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne)
  have hs := (filtered_radon ha hcont hi hf).1
  have heq : (fun t => ∫ x, P t x) =ᵐ[volume.restrict (Ioo (-π) π)] betaPair K φ := by
    filter_upwards [hs] with t hfreq
    obtain ⟨_,_,ht⟩ := hc t
    exact (integral_congr_ae (he t).symm).trans (ht.ramp_pair hk (hp t) hi hB (hP t).2.2 hfreq)
  obtain ⟨hia,hea⟩ := radon_complement hk.measurableSet hk.measure_lt_top.ne hcont hi hf
  refine ⟨hia.congr heq.symm, ?_⟩
  have htotal : (∫ z, φ z) = inner ℂ (k.toLp 2) (f.toLp 2 (volume : Measure ℝ)) := by
    simp_rw [φ, wignerLp_schwartz, wigner_total hh]
  rw [integral_congr_ae heq, hea, localization_inner, ← htotal,
    ← integral_add_compl hk.measurableSet hi, add_sub_cancel_left]

#print axioms segment_angular_response

/-- The bounded extension candidate for the singular averaged form.
Its agreement with the form is proved below for all Schwartz pairs. -/
def ovalExteriorOp {h : ℝ} (hh : 0 < h) (hk : IsCompact K)
    {j : ℝ × ℝ → ℝ} {M : ℝ} (hj : Measurable j) (hb : ∀ p, |j p| ≤ M) :
    WaveSpace →L[ℂ] WaveSpace :=
  1 - localization hh hk - ovalCorrection hh hj hb

variable {χ : ℝ → ℝ} (hone : χ 0 = 1)
    (hj : Measurable (ovalFamilyGamma K l u G χ))
    {M : ℝ} (hb : ∀ p, |ovalFamilyGamma K l u G χ p| ≤ M)

include hk hc hp hone hj hb in
/-- The singular exterior quadrature gives the full complex cross form.
No boundedness of an individual singular multiplier is assumed. -/
theorem ovalExteriorOp_inner {h : ℝ} (hh : 0 < h) (f k : 𝓢(ℝ, ℂ)) :
    let α := ovalFamilyAlpha K l u G χ
    let A := fun t x => (α (t,x) : ℂ) * rotatedProduct hh t f k x
    (∀ t, Integrable (A t)) ∧
      IntegrableOn (fun t => ∫ x, A t x) (Ioo (-π) π) ∧
      inner ℂ (k.toLp 2) (ovalExteriorOp hh hk hj hb (f.toLp 2)) =
        (2 * (π:ℂ))⁻¹ * (∫ t in Ioo (-π) π, ∫ x, A t x) := by
  intro α A
  let P := fun t x => lineResponse K t (l t) (u t) (G t) x * rotatedProduct hh t f k x
  let γ := fun p => (ovalFamilyGamma K l u G χ p : ℂ)
  let J := fun t x => γ (t,x) * rotatedProduct hh t f k x
  have hγ : Measurable γ := Complex.continuous_ofReal.measurable.comp hj
  have hγb (p : ℝ × ℝ) : ‖γ p‖ ≤ M := by
    simpa only [γ, Complex.norm_real, Real.norm_eq_abs] using hb p
  obtain ⟨hP,iP,eP⟩ := segment_angular_response hk hc hp hh f k
  obtain ⟨hJ,iJ⟩ := bounded_angle hγ ((norm_nonneg _).trans (hγb (0,0))) hγb hh f k
  have he (t : ℝ) : (P t - J t) =ᵐ[volume] A t := by
    obtain ⟨_,_,ht⟩ := hc t
    have hsum := ovalDensity_lineResponse ht.convex ht.opened (ht.analytic.mono ht.sub)
      (ht.mem_segment (left_mem_Icc.mpr ht.order.le))
      (ht.mem_segment (right_mem_Icc.mpr ht.order.le)) ht.order ht.real (hp t) hone
    filter_upwards [hsum] with x hx
    simp only [Pi.sub_apply, P, J, A, γ, α, ovalFamilyAlpha, ovalFamilyGamma,
      ← hx, Complex.ofReal_add, add_mul, add_sub_cancel_right]
  have ea (t : ℝ) : (∫ x, A t x) = (∫ x, P t x) - ∫ x, J t x := by
    rw [← integral_congr_ae (he t)]
    exact integral_sub (hP t) (hJ t)
  refine ⟨fun t => ((hP t).sub (hJ t)).congr (he t), ?_, ?_⟩
  · simp_rw [ea]
    exact iP.sub iJ
  · have eJ : inner ℂ (k.toLp 2) (ovalCorrection hh hj hb (f.toLp 2)) =
        (2 * (π:ℂ))⁻¹ * (∫ t in Ioo (-π) π, ∫ x, J t x) := by
      rw [ovalCorrection, averageOp_inner]
      simp only [directionOp, ridgeOperator_inner]
      rfl
    let v : WaveSpace := f.toLp 2 volume
    let w : WaveSpace := k.toLp 2 volume
    change inner ℂ w (v - localization hh hk v - ovalCorrection hh hj hb v) = _
    simp_rw [ea]
    rw [integral_sub iP iJ, mul_sub, inner_sub_right, inner_sub_right, eJ, eP]

#print axioms ovalExteriorOp_inner

include hk hc hp hone hj hb in
/-- The exterior diagonal is real, before any sign assumption. -/
theorem ovalExteriorOp_diagonal {h : ℝ} (hh : 0 < h) (f : 𝓢(ℝ, ℂ)) :
    let α := ovalFamilyAlpha K l u G χ
    let v := f.toLp 2 (volume : Measure ℝ)
    (∀ t, Integrable (fun x => α (t,x) * ‖oscillatorRotation hh t v x‖^2)) ∧
      Integrable (lineForm hh α v) (volume.restrict (Ioo (-π) π)) ∧
      inner ℂ v (ovalExteriorOp hh hk hj hb v) =
        (↑((2*π)⁻¹ * (∫ t in Ioo (-π) π, lineForm hh α v t) : ℝ) : ℂ) := by
  intro α v
  obtain ⟨hA,iA,eA⟩ := ovalExteriorOp_inner hk hc hp hone hj hb hh f f
  simp only [rotatedProduct, rotatedWave, Complex.mul_conj', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, integral_complex_ofReal] at hA iA eA
  refine ⟨fun t => (hA t).re, Integrable.re iA, ?_⟩
  rw [eA]
  push_cast
  rfl

include hk hc hp hone hj hb in
/-- The two convergent real forms used in the coherent comparison. -/
theorem oval_segment_split {h : ℝ} (hh : 0 < h) (f : 𝓢(ℝ, ℂ)) :
    let α := ovalFamilyAlpha K l u G χ
    (∀ θ, Integrable (fun s => α (θ,s) * ‖oscillatorRotation hh θ (f.toLp 2 volume) s‖^2)) ∧
    Integrable (lineForm hh α (f.toLp 2 volume)) (volume.restrict (Ioo (-π) π)) ∧
    ‖f.toLp 2 (volume : Measure ℝ)‖^2 -
      (inner ℂ (f.toLp 2 volume) (localization hh hk (f.toLp 2 volume))).re =
      (2*π)⁻¹ * (∫ θ in Ioo (-π) π, lineForm hh α (f.toLp 2 volume) θ) +
      (inner ℂ (f.toLp 2 volume) (ovalCorrection hh hj hb (f.toLp 2 volume))).re := by
  intro α
  obtain ⟨hi, ht, he⟩ := ovalExteriorOp_diagonal hk hc hp hone hj hb hh f
  refine ⟨hi,ht,?_⟩
  let v := f.toLp 2 (volume : Measure ℝ)
  change inner ℂ v (v - localization hh hk v - ovalCorrection hh hj hb v) = _ at he
  have hr := congrArg Complex.re he
  have hs : inner ℂ v v = (‖v‖ : ℂ)^2 := inner_self_eq_norm_sq_to_K _
  rw [inner_sub_right, inner_sub_right, Complex.sub_re, Complex.sub_re, hs,
    ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re] at hr
  exact sub_eq_iff_eq_add.mp hr

#print axioms ovalExteriorOp_diagonal
#print axioms oval_segment_split
end Wigner.Oval
