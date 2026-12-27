module
public import DiskRay

@[expose] public section

/-!
Plane Schwartz tests in a small ball. Their Radon slices are supported
in a fixed interval with bounds independent of direction. The pairing
with the averaged correction is precisely the pairing with those slices.
-/

noncomputable section
namespace Wigner.Strip.Interior
open Real Set MeasureTheory Filter Topology Metric Wigner.Fock
open scoped SchwartzMap Interval

variable {r R M : ℝ} {φ : 𝓢(ℂ, ℂ)} {w : ℝ × ℝ → ℂ}

private lemma test_coordinates (hs : tsupport ⇑φ ⊆ ball 0 r) {t x y : ℝ}
    (hne : φ (ray t x y) ≠ 0) : x ∈ Ioo (-r) r ∧ y ∈ Ioo (-r) r := by
  have hz := hs (subset_closure (Function.mem_support.mpr hne))
  have hn : ‖coordinate x y‖ < r := by simpa [ray] using hz
  have hx : |x| ≤ ‖coordinate x y‖ := by
    simpa [coordinate] using Complex.abs_re_le_norm (coordinate x y)
  have hy : |y| ≤ ‖coordinate x y‖ := by
    simpa [coordinate] using Complex.abs_im_le_norm (coordinate x y)
  exact ⟨abs_lt.mp (hx.trans_lt hn), abs_lt.mp (hy.trans_lt hn)⟩

theorem test_slice_zero (hs : tsupport ⇑φ ⊆ ball 0 r) (t : ℝ) {x : ℝ}
    (hx : x ∉ Ioo (-r) r) : radonSlice φ t x = 0 := by
  have he (y : ℝ) : φ (ray t x y) = 0 := by
    by_contra hn
    exact hx (test_coordinates hs hn).1
  simp only [radonSlice, he, integral_zero]

theorem test_slice_family (hs : tsupport ⇑φ ⊆ ball 0 r) :
    ∃ A B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, Integrable (radonSlice φ t) ∧
      (∫ x, ‖radonSlice φ t x‖) ≤ A ∧ ∀ x, ‖radonSlice φ t x‖ ≤ B := by
  let C := SchwartzMap.seminorm ℂ 0 0 φ
  let J := Ioo (-r) r
  let B := ∫ _ in J, C
  have hB : 0 ≤ B := integral_nonneg (fun _ => (norm_nonneg _).trans (φ.norm_le_seminorm ℂ 0))
  refine ⟨∫ _ in J, B, B, hB, ?_⟩
  intro t
  have hb (x : ℝ) : ‖radonSlice φ t x‖ ≤ B := by
    have he (y : ℝ) (hy : y ∉ J) : φ (ray t x y) = 0 := by
      by_contra hn
      exact hy (test_coordinates hs hn).2
    rw [radonSlice, ← setIntegral_eq_integral_of_forall_compl_eq_zero he]
    exact norm_integral_le_of_norm_le (integrableOn_const (s := J))
      (Eventually.of_forall fun y => φ.norm_le_seminorm ℂ (ray t x y))
  have hi := radonSlice_integrable φ.integrable t
  refine ⟨hi, ?_, hb⟩
  have hz (x : ℝ) (hx : x ∉ J) : ‖radonSlice φ t x‖ = 0 :=
    by rw [test_slice_zero hs t hx, norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact integral_mono hi.norm.integrableOn integrableOn_const hb

/-- Pull the bounded average back to the physical projections of a plane test. -/
theorem ridgeAverage_test (hw : Measurable w) (hM : ∀ p, ‖w p‖ ≤ M) {u : ℂ → ℂ}
    (hu : Integrable u) :
    (∫ z, ridgeAverage w z * u z) =
      (2 * (π : ℂ))⁻¹ * ∫ t in Ioo (-π) π, ∫ x, w (t, x) * radonSlice u t x := by
  let μ := volume.restrict (Ioo (-π) π)
  let F (t : ℝ) (z : ℂ) := w (t, lineProjection t z) * u z
  have hp : Continuous (fun p : ℝ × ℂ => (p.1, lineProjection p.1 p.2)) := by
    unfold lineProjection
    fun_prop
  have hi : Integrable (Function.uncurry F) (μ.prod volume) :=
    (hu.comp_snd μ).bdd_mul (hw.comp hp.measurable).aestronglyMeasurable
      (Eventually.of_forall fun p => hM (p.1, lineProjection p.1 p.2))
  have he (t : ℝ) : (∫ x, w (t, x) * radonSlice u t x) = ∫ z, F t z := by
    have hc := ((planeChart_mp t).integrable_comp_emb (planeChart t).measurableEmbedding).mpr hu
    rw [Measure.volume_eq_prod] at hc
    rw [← (planeChart_mp t).integral_comp (planeChart t).measurableEmbedding, Measure.volume_eq_prod]
    simp only [F, planeChart_apply, lineProjection_ray]
    rw [integral_prod]
    · simp only [radonSlice, integral_const_mul]
    · simpa only [Function.comp_def, planeChart_apply] using!
        hc.bdd_mul (hw.comp (measurable_const.prodMk measurable_fst)).aestronglyMeasurable
          (Eventually.of_forall fun p => hM (t, p.1))
  simp_rw [he]
  rw [integral_integral_swap hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  unfold ridgeAverage F
  rw [integral_mul_const, mul_assoc]

theorem ridgeAverage_continuousOn_ball
    (hf : ContinuousOn w {p | |p.2| ≤ R}) :
    ContinuousOn (ridgeAverage w) (ball 0 R) := by
  let F (z : ℂ) (t : ℝ) := w (t, lineProjection t z)
  have hc : ContinuousOn (Function.uncurry F) (ball (0 : ℂ) R ×ˢ [[-π, π]]) := by
    have hp : Continuous (fun p : ℂ × ℝ => (p.2, lineProjection p.2 p.1)) := by
      unfold lineProjection
      fun_prop
    exact hf.comp hp.continuousOn (fun p h => (projection_bound _ _).trans
      (show ‖p.1‖ < R by simpa using h.1).le)
  have ht := cont_interval (F := F) hc
  refine (continuousOn_const (c := (2 * (π : ℂ))⁻¹) |>.mul ht).congr ?_
  intro z _
  rw [Pi.mul_apply, ridgeAverage, intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    integral_Ioc_eq_integral_Ioo]

#print axioms test_slice_family
#print axioms ridgeAverage_test
#print axioms ridgeAverage_continuousOn_ball

end Wigner.Strip.Interior
