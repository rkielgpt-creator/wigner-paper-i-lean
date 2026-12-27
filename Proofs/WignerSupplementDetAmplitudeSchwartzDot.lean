module
public import WignerSupplementLocalFamilyClipDot
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section

/-! A single compact smooth amplitude agrees with the literal
positive determinant factor on a fixed sufficiently small square.
The determinant is harmless outside the local regular region:
replace it by a positive convex interpolation with 1, then multiply
by the compact bump. The resulting Fourier transform is integrable
because it is a genuinely constructed Schwartz function. -/

noncomputable section
namespace Wigner.SupplementPV
open MeasureTheory Complex Set Flandrin Flandrin.Graph
open scoped Matrix Topology SchwartzMap FourierTransform RealInnerProductSpace ContDiff

abbrev LocalFourierPlaneDot := WithLp 2 (ℝ × ℝ)

def localGraphDetDot {d : ℕ} (P Q : Mat d) (z : LocalFourierPlaneDot) : ℝ :=
  (1 + paperJ d * graphLocalQuadraticDot P Q (WithLp.ofLp z)).det

theorem localGraphDet_contDiff_dot {d : ℕ} (P Q : Mat d) :
    ContDiff ℝ ∞ (localGraphDetDot P Q) := by
  classical
  unfold localGraphDetDot graphLocalQuadraticDot
  have hf : ContDiff ℝ ∞ (fun z : LocalFourierPlaneDot => (WithLp.ofLp z).1) :=
    (WithLp.fstL 2 ℝ ℝ ℝ).contDiff
  have hg : ContDiff ℝ ∞ (fun z : LocalFourierPlaneDot => (WithLp.ofLp z).2) :=
    (WithLp.sndL 2 ℝ ℝ ℝ).contDiff
  simp only [Matrix.det_apply', Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
    smul_eq_mul]
  fun_prop

theorem localGraphDet_zero_dot {d : ℕ} (P Q : Mat d) :
    localGraphDetDot P Q 0 = 1 := by
  simp [localGraphDetDot, graphLocalQuadraticDot]

theorem localGraphDet_positive_ball_dot {d : ℕ} (P Q : Mat d) :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ Metric.ball (0:LocalFourierPlaneDot) R,
      0 < localGraphDetDot P Q z := by
  have hc := (localGraphDet_contDiff_dot P Q).continuous
  have h0 : 0 < localGraphDetDot P Q 0 := by rw [localGraphDet_zero_dot]; norm_num
  have h : ∀ᶠ z in 𝓝 (0:LocalFourierPlaneDot), 0 < localGraphDetDot P Q z :=
    hc.continuousAt.tendsto.eventually (lt_mem_nhds h0)
  obtain ⟨R,hR,h⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨R,hR,fun z hz => h (Metric.mem_ball.mp hz)⟩

/-- Global positive determinant replacement, not a new phase.
On every point where the bump is one, this is the actual D. -/
def positiveDetInterpolationDot (χ D : LocalFourierPlaneDot → ℝ)
    (z : LocalFourierPlaneDot) : ℝ := (1-χ z) + χ z * D z

theorem positiveDetInterpolation_pos_dot
    (χ D : LocalFourierPlaneDot → ℝ)
    (hχ₀ : ∀ z, 0 ≤ χ z) (hχ₁ : ∀ z, χ z ≤ 1)
    (hD : ∀ z, χ z ≠ 0 → 0 < D z) (z : LocalFourierPlaneDot) :
    0 < positiveDetInterpolationDot χ D z := by
  unfold positiveDetInterpolationDot
  by_cases h : χ z = 0
  · simp [h]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (hχ₁ z))
      (mul_pos (lt_of_le_of_ne (hχ₀ z) (Ne.symm h)) (hD z h))

theorem positiveDetInterpolation_contDiff_dot
    (χ D : LocalFourierPlaneDot → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hD : ContDiff ℝ ∞ D) :
    ContDiff ℝ ∞ (positiveDetInterpolationDot χ D) := by
  unfold positiveDetInterpolationDot
  fun_prop

def compactDetAmplitudeRealDot (χ D : LocalFourierPlaneDot → ℝ)
    (z : LocalFourierPlaneDot) : ℝ :=
  χ z * (Real.sqrt (positiveDetInterpolationDot χ D z))⁻¹

theorem compactDetAmplitude_contDiff_dot
    (χ D : LocalFourierPlaneDot → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hD : ContDiff ℝ ∞ D)
    (hpos : ∀ z, 0 < positiveDetInterpolationDot χ D z) :
    ContDiff ℝ ∞ (fun z => (compactDetAmplitudeRealDot χ D z : ℂ)) := by
  have hdet := positiveDetInterpolation_contDiff_dot χ D hχ hD
  have hsqrt := hdet.sqrt (fun z => (hpos z).ne')
  have hi := hsqrt.inv (fun z => (Real.sqrt_pos.mpr (hpos z)).ne')
  have hr : ContDiff ℝ ∞ (compactDetAmplitudeRealDot χ D) := by
    unfold compactDetAmplitudeRealDot
    exact hχ.mul hi
  exact Complex.ofRealCLM.contDiff.comp hr

theorem compactDetAmplitude_compact_dot
    (χ D : LocalFourierPlaneDot → ℝ) (hχ : HasCompactSupport χ) :
    HasCompactSupport (fun z => (compactDetAmplitudeRealDot χ D z : ℂ)) := by
  have h : HasCompactSupport (compactDetAmplitudeRealDot χ D) := by
    unfold compactDetAmplitudeRealDot
    exact hχ.mul_right
  change HasCompactSupport (Complex.ofRealCLM ∘ compactDetAmplitudeRealDot χ D)
  exact h.comp_left rfl

theorem compactDetAmplitude_eq_dot
    (χ D : LocalFourierPlaneDot → ℝ) {z : LocalFourierPlaneDot} (hz : χ z = 1) :
    (compactDetAmplitudeRealDot χ D z : ℂ) = (Real.sqrt (D z) : ℂ)⁻¹ := by
  simp [compactDetAmplitudeRealDot, positiveDetInterpolationDot, hz]

theorem localFourierPlane_square_norm_dot {R : ℝ} (hR : 0 < R)
    {p : ℝ × ℝ} (hx : |p.1| ≤ R/4) (hy : |p.2| ≤ R/4) :
    ‖(WithLp.toLp 2 p : LocalFourierPlaneDot)‖ ≤ R/2 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 p : LocalFourierPlaneDot)
  change ‖(WithLp.toLp 2 p : LocalFourierPlaneDot)‖^2 =
    ‖p.1‖^2 + ‖p.2‖^2 at h
  simp only [Real.norm_eq_abs] at h
  by_contra! hn
  have hx' := mul_nonneg (sub_nonneg.mpr hx) (by positivity : 0 ≤ R/4+|p.1|)
  have hy' := mul_nonneg (sub_nonneg.mpr hy) (by positivity : 0 ≤ R/4+|p.2|)
  have hn' := mul_pos (sub_pos.mpr hn)
    (by positivity : 0 < ‖(WithLp.toLp 2 p : LocalFourierPlaneDot)‖+R/2)
  nlinarith

/-- A single compact Schwartz amplitude, used for all finite masks
and character frequencies on the smaller physical square. -/
theorem localGraphSchwartzAmplitude_exists_dot {d : ℕ} (P Q : Mat d) :
    ∃ r : ℝ, 0 < r ∧ ∃ μ : 𝓢(LocalFourierPlaneDot,ℂ),
      ∀ p : ℝ × ℝ, |p.1| ≤ 15*r → |p.2| ≤ 15*r →
        0 < localGraphDetDot P Q (WithLp.toLp 2 p) ∧
        μ (WithLp.toLp 2 p) =
          (Real.sqrt (localGraphDetDot P Q (WithLp.toLp 2 p)) : ℂ)⁻¹ := by
  obtain ⟨R,hR,hD⟩ := localGraphDet_positive_ball_dot P Q
  let χ : ContDiffBump (0:LocalFourierPlaneDot) :=
    ⟨R/2,3*R/4,by positivity,by linarith⟩
  have hDχ (z : LocalFourierPlaneDot) (hz : χ z ≠ 0) :
      0 < localGraphDetDot P Q z := by
    have hm : z ∈ Function.support (χ : LocalFourierPlaneDot → ℝ) := hz
    rw [χ.support_eq] at hm
    exact hD z (Metric.ball_subset_ball (show χ.rOut ≤ R by
      change 3*R/4 ≤ R; linarith) hm)
  have hpos : ∀ z, 0 < positiveDetInterpolationDot χ (localGraphDetDot P Q) z :=
    positiveDetInterpolation_pos_dot χ _ (fun _ => χ.nonneg) (fun _ => χ.le_one) hDχ
  have hcs := compactDetAmplitude_compact_dot
    (χ : LocalFourierPlaneDot → ℝ) (localGraphDetDot P Q) χ.hasCompactSupport
  have hs := compactDetAmplitude_contDiff_dot
    (χ : LocalFourierPlaneDot → ℝ) (localGraphDetDot P Q) χ.contDiff
    (localGraphDet_contDiff_dot P Q) hpos
  let μ := hcs.toSchwartzMap hs
  refine ⟨R/64,by positivity,μ,?_⟩
  intro p hx hy
  have hn := localFourierPlane_square_norm_dot hR
    (show |p.1| ≤ R/4 by linarith) (show |p.2| ≤ R/4 by linarith)
  have hc : χ (WithLp.toLp 2 p) = 1 := χ.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hn)
  refine ⟨hDχ _ (by rw [hc]; norm_num),?_⟩
  change (compactDetAmplitudeRealDot χ (localGraphDetDot P Q)
    (WithLp.toLp 2 p) : ℂ) = _
  exact compactDetAmplitude_eq_dot χ _ hc

#print axioms localGraphDet_contDiff_dot
#print axioms positiveDetInterpolation_pos_dot
#print axioms compactDetAmplitude_contDiff_dot
#print axioms compactDetAmplitude_compact_dot
#print axioms localGraphSchwartzAmplitude_exists_dot
end Wigner.SupplementPV
