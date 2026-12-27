module
public import SchwartzSubgraph
public import NegativeCorrection
public import StripShearDilation
public import OvalFlatTransfer

@[expose] public section

/-!
# Convex quadratics have index zero

Paper I, Theorem 3.2, converse. The all-dilation disk estimate is
the zero-shear case of the spectral bound in the planar library.
Affine covariance gives the bound for ellipses. For each ε > 0 add
ε² times the squared Euclidean norm to the quadratic inequality and
increase its upper limit by ε. This perturbation retains each boundary
point for all sufficiently small ε, even for affine heights.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Real MeasureTheory Set Metric Wigner.Fock Wigner.Oval Wigner.Strip.Shear
open scoped Pointwise

theorem disk_mass_le (f : WaveSpace) (R : ℝ) :
    (∫ z in {z : ℂ | ‖z‖^2 ≤ R}, wignerLp 1 f f z).re ≤ ‖f‖^2 := by
  by_cases hR : 0 < R
  · obtain ⟨η,hη,d,_,_,hs⟩ := shear_dilation_gap
    obtain ⟨hk,_,hgap⟩ := hs 0 (by simpa using hη)
    have hb := ((localizationExcess_le_iff zero_lt_one (hk.smul (√R))).mp
      (hgap (√R) (sqrt_pos.mpr hR)).2.2.2.2.le).2 f
    have he : shearMask 0 = closedBall (0:ℂ) 1 := by
      ext z
      rw [mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [shearMask,sq]
    have hset : √R • shearMask 0 = {z : ℂ | ‖z‖^2 ≤ R} := by
      rw [he, _root_.smul_closedBall _ _ zero_le_one, smul_zero, Real.norm_of_nonneg
        (sqrt_nonneg _), mul_one]
      ext z
      rw [mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg _),
        sq_sqrt hR.le]
      rfl
    simpa only [hset,add_zero,one_mul] using hb
  · have hm : volume {z : ℂ | ‖z‖^2 ≤ R} = 0 := by
      refine measure_mono_null (t := {(0:ℂ)}) ?_ (measure_singleton _)
      intro z hz
      exact norm_eq_zero.mp (le_antisymm
        (le_of_sq_le_sq ((show ‖z‖^2 ≤ R from hz).trans
          ((le_of_not_gt hR).trans (sq_nonneg _))) le_rfl) (norm_nonneg z))
    rw [setIntegral_measure_zero _ hm,Complex.zero_re]
    exact sq_nonneg _

theorem squeezed_disk_mass_le (f : WaveSpace) {s : ℝ} (hs : 0 < s)
    (u v R : ℝ) :
    (∫ z in {z : ℂ | (u+s*z.re)^2 + (v+s⁻¹*z.im)^2 ≤ R},
      wignerLp 1 f f z).re ≤ ‖f‖^2 := by
  let w : ℂ := ⟨u,v⟩
  have hb := disk_mass_le (affineWave hs w 0 f) R
  rw [affineWave_integral, affineWave_norm] at hb
  have he : affinePhase w 0 s ⁻¹' {z : ℂ | ‖z‖^2 ≤ R} =
      {z : ℂ | (u+s*z.re)^2 + (v+s⁻¹*z.im)^2 ≤ R} := by
    ext z
    change ‖w + circleMap 0 1 0 * phaseSqueeze s z‖^2 ≤ R ↔ _
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [circleMap,phaseSqueeze,w,sq]
  rwa [he] at hb


private theorem ellipse_parameters {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (b c : ℝ) :
    ∃ s u v R : ℝ, 0 < s ∧ ∀ x p : ℝ,
      (a*x^2 + b*x + c + d*p^2 ≤ p ↔ (u+s*x)^2 + (v+s⁻¹*p)^2 ≤ R) := by
  let s := √(√(a/d))
  let t := d*s^2
  have hs : 0 < s := by unfold s; positivity
  have ht : 0 < t := by unfold t; positivity
  have h₁ : t*s^2 = a := by
    rw [show t = d*s^2 from rfl, mul_assoc, ← sq, show s = √(√(a/d)) from rfl,
      sq_sqrt (sqrt_nonneg _), sq_sqrt (div_pos ha hd).le, mul_div_cancel₀ _ hd.ne']
  have h₂ : t*(s⁻¹)^2 = d := by
    unfold t
    rw [inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ hs.ne')]
  let u := b/(2*t*s)
  let v := -s/(2*t)
  let R := u^2+v^2-c/t
  have h₃ : 2*t*s*u = b := mul_div_cancel₀ _ (by positivity)
  have h₄ : 2*t*s⁻¹*v = -1 := by unfold v; field_simp
  refine ⟨s,u,v,R,hs,fun x p => ?_⟩
  have heq : a*x^2 + b*x + c + d*p^2 - p =
      t * ((u+s*x)^2 + (v+s⁻¹*p)^2 - R) := by
    unfold R
    have h₅ := mul_div_cancel₀ c ht.ne'
    linear_combination - x^2 * h₁ - p^2 * h₂ - x * h₃ - p * h₄ - h₅
  rw [← sub_nonpos, heq, ← mul_zero t, mul_le_mul_iff_right₀ ht, sub_nonpos]

theorem ellipse_mass_le (f : WaveSpace) {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (b c : ℝ) :
    (∫ z in {z : ℂ | a*z.re^2 + b*z.re + c + d*z.im^2 ≤ z.im},
       wignerLp 1 f f z).re ≤ ‖f‖^2 := by
  obtain ⟨s,u,v,R,hs,he⟩ := ellipse_parameters ha hd b c
  simp_rw [he]
  exact squeezed_disk_mass_le f hs u v R

#print axioms ellipse_mass_le

open Filter Topology
open scoped SchwartzMap

private def ellipseCut (a b c ε : ℝ) : Set ℂ :=
  {z | (a+ε^2)*z.re^2 + b*z.re + (c-ε) + ε^2*z.im^2 ≤ z.im}

private theorem ellipseCut_measurable (a b c ε : ℝ) :
    MeasurableSet (ellipseCut a b c ε) :=
  measurableSet_le (by fun_prop) Complex.continuous_im.measurable

private theorem ellipseCut_eventually (a b c : ℝ) (z : ℂ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      z ∈ ellipseCut a b c ε ↔ a*z.re^2 + b*z.re + c ≤ z.im := by
  let F (ε : ℝ) := (a+ε^2)*z.re^2 + b*z.re + (c-ε) + ε^2*z.im^2
  by_cases h : a*z.re^2 + b*z.re + c ≤ z.im
  · have ht₀ : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have ht : Tendsto (fun ε : ℝ => ε*(z.re^2+z.im^2)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using ht₀.mul_const (z.re^2+z.im^2)
    filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds zero_lt_one)]
      with ε hε hu
    have hp : 0 < ε := hε
    refine iff_of_true ?_ h
    change F ε ≤ z.im
    unfold F
    change ε*(z.re^2+z.im^2) < 1 at hu
    linarith [mul_le_mul_of_nonneg_left hu.le hp.le]
  · have hc : Continuous F := by unfold F; fun_prop
    have h₀ : z.im < F 0 := by simpa [F] using lt_of_not_ge h
    filter_upwards [(hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.eventually_const_lt h₀]
      with ε hε using iff_of_false (not_le.mpr hε) h

/-- The epigraph mass bound on integrable diagonal Wigner distributions. -/
theorem quadratic_epigraph_le {a : ℝ} (ha : 0 ≤ a) (b c : ℝ)
    {f : WaveSpace} (hi : Integrable (wignerLp 1 f f)) :
    (∫ z in {z : ℂ | a*z.re^2 + b*z.re + c ≤ z.im}, wignerLp 1 f f z).re ≤ ‖f‖^2 := by
  let K := {z : ℂ | a*z.re^2 + b*z.re + c ≤ z.im}
  have hm : MeasurableSet K := measurableSet_le (by fun_prop) Complex.continuous_im.measurable
  let W := wignerLp 1 f f
  have ht : Tendsto (fun ε => ∫ z in ellipseCut a b c ε, W z)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ z in K, W z)) := by
    simp_rw [← integral_indicator (ellipseCut_measurable _ _ _ _), ← integral_indicator hm]
    apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖W z‖)
    · exact Eventually.of_forall fun ε =>
        hi.aestronglyMeasurable.indicator (ellipseCut_measurable _ _ _ ε)
    · exact Eventually.of_forall fun ε => ae_of_all _ fun z =>
        norm_indicator_le_norm_self W z
    · exact hi.norm
    · apply ae_of_all
      intro z
      apply tendsto_const_nhds.congr'
      filter_upwards [ellipseCut_eventually a b c z] with ε he
      change z ∈ ellipseCut a b c ε ↔ z ∈ K at he
      simp only [indicator, he]
  apply le_of_tendsto ht.re
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hpos : 0 < ε := hε
  exact ellipse_mass_le f (add_pos_of_nonneg_of_pos ha (sq_pos_of_pos hpos))
    (sq_pos_of_pos hpos) b (c-ε)

/-- Positivity of the complementary form holds for affine heights too. -/
theorem quadratic_subgraph_nonneg {a : ℝ} (ha : 0 ≤ a) (b c : ℝ) (u : 𝓢(ℝ,ℂ)) :
    0 ≤ (subgraphForm (fun x => a*x^2 + b*x + c) u u).re := by
  have hi := plane_wigner_integrable one_pos u u
  have he := quadratic_epigraph_le ha b c hi
  have hm : MeasurableSet {z : ℂ | a*z.re^2 + b*z.re + c ≤ z.im} :=
    measurableSet_le (by fun_prop) Complex.continuous_im.measurable
  have ht := congrArg Complex.re (integral_add_compl hm hi)
  rw [wignerLp_total zero_lt_one hi, Complex.add_re,
    (show (inner ℂ (u.toLp 2 (volume : Measure ℝ)) (u.toLp 2 volume)).re =
      ‖u.toLp 2 (volume : Measure ℝ)‖^2 from (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm)] at ht
  simp only [compl_ofPred, not_le] at ht
  rw [subgraphForm_apply]
  linarith

theorem quadratic_index_le (k : ℕ) {a : ℝ} (ha : 0 ≤ a) (b c : ℝ) :
    IndexLE (subgraphForm (fun x => a*x^2 + b*x + c)) k := by
  intro v hv hn
  exact (quadratic_subgraph_nonneg ha b c (v 0)).not_gt
    (hn _ (Submodule.subset_span (Set.mem_range_self 0)) (hv.ne_zero 0))

theorem quadratic_index_zero {a : ℝ} (ha : 0 ≤ a) (b c : ℝ) :
    IndexLE (subgraphForm (fun x => a*x^2 + b*x + c)) 0 :=
  quadratic_index_le 0 ha b c

#print axioms disk_mass_le
#print axioms squeezed_disk_mass_le
#print axioms quadratic_index_le
#print axioms quadratic_epigraph_le
#print axioms quadratic_subgraph_nonneg
#print axioms quadratic_index_zero
end Wigner.NegativeCorrection
