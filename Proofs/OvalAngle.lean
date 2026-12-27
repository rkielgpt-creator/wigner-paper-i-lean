module
public import RidgeAssembly
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

@[expose] public section

noncomputable section
namespace Wigner.Fock
open Real Set
open scoped ComplexConjugate

/-- Signed excess above the upper endpoint of the actual projection. -/
def ovalGap (K : Set ℂ) (z : ℂ) (θ : ℝ) : ℝ :=
  lineProjection θ z - sSup (lineProjection θ '' K)

/-- End of the positive directions in a quarter turn from the nearest normal. -/
def ovalAngleEnd (u : ℝ → ℝ) : ℝ :=
  sSup {r ∈ Icc 0 (π / 2) | 0 < u r}

variable {K : Set ℂ} {z : ℂ} {θ σ ρ t r : ℝ}

private lemma oval_proj_sub (a : ℝ) (z y : ℂ) :
    lineProjection a (z - y) = lineProjection a z - lineProjection a y := by
  simp only [lineProjection, Complex.sub_re, Complex.sub_im]
  ring

theorem ovalGap_le (hK : IsCompact K) {y : ℂ} (hy : y ∈ K) (z : ℂ) (a : ℝ) :
    ovalGap K z a ≤ lineProjection a (z - y) := by
  rw [ovalGap, oval_proj_sub]
  have hc : Continuous (lineProjection a) := by unfold lineProjection; fun_prop
  exact sub_le_sub_left (le_csSup (hK.image hc).bddAbove (mem_image_of_mem _ hy)) _

theorem le_ovalGap (hne : K.Nonempty) {c : ℝ}
    (h : ∀ y ∈ K, c ≤ lineProjection θ (z - y)) : c ≤ ovalGap K z θ := by
  apply le_sub_comm.mpr
  apply csSup_le (hne.image _)
  rintro _ ⟨y, hy, rfl⟩
  exact le_sub_comm.mp (by rw [← oval_proj_sub]; exact h y hy)

/-- The projection theorem supplies the separating direction and excludes
positive gaps on the opposite closed semicircle. -/
theorem exists_ovalGap_normal (hK : IsCompact K) (hne : K.Nonempty) (hconv : Convex ℝ K)
    (hρ : 0 < ρ) (hz : ρ ≤ Metric.infDist z K) :
    ∃ θ : ℝ, ρ ≤ ovalGap K z θ ∧ ∀ t : ℝ, 0 < ovalGap K z (θ + t) → 0 < cos t := by
  obtain ⟨p, hp, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hK.isComplete hconv z
  have hd : ρ ≤ ‖z - p‖ := by
    simpa [dist_eq_norm] using hz.trans (Metric.infDist_le_dist_of_mem hp)
  have hpos := hρ.trans_le hd
  have he (t : ℝ) :
      lineProjection ((z - p).arg + t) (z - p) = ‖z - p‖ * cos t := by
    rw [lineProjection, cos_add, sin_add, ← Complex.norm_mul_cos_arg (z - p),
      ← Complex.norm_mul_sin_arg (z - p)]
    linear_combination ‖z - p‖ * cos t * Real.sin_sq_add_cos_sq (z - p).arg
  refine ⟨(z - p).arg, le_ovalGap hne ?_, ?_⟩
  · intro y hy
    have hy' := (norm_eq_iInf_iff_real_inner_le_zero hconv hp).mp hmin y hy
    have hw : ‖z - p‖ * lineProjection (z - p).arg (y - p) = inner ℝ (z - p) (y - p) := by
      change _ = ((y - p) * conj (z - p)).re
      rw [lineProjection, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      simp only [mul_add, mul_left_comm ‖z - p‖, Complex.norm_mul_cos_arg,
        Complex.norm_mul_sin_arg]
      ring
    have hle := nonpos_of_mul_nonpos_right (hw.trans_le hy') hpos
    have he0 := he 0
    rw [add_zero, cos_zero, mul_one] at he0
    rw [oval_proj_sub] at hle he0 ⊢
    linarith
  · intro t ht
    exact pos_of_mul_pos_right (by rw [← he]; exact ht.trans_le (ovalGap_le hK hp _ _)) hpos.le

private lemma oval_proj_sin (hσ : σ = 1 ∨ σ = -1) (θ t r : ℝ) (w : ℂ) :
    sin r * lineProjection (θ + σ * t) w =
      sin (r - t) * lineProjection θ w + sin t * lineProjection (θ + σ * r) w := by
  rcases hσ with rfl | rfl <;>
    simp only [lineProjection, one_mul, neg_mul, cos_add, sin_add, sin_sub, cos_neg, sin_neg] <;>
    ring

/-- Sine interpolation of two separating directions, before taking the
supremum of the admissible angles. Both orientations are allowed. -/
theorem ovalGap_sin_lower (hK : IsCompact K) (hne : K.Nonempty)
    (hρ : 0 < ρ) (hθ : ρ ≤ ovalGap K z θ) (hσ : σ = 1 ∨ σ = -1)
    (ht : 0 ≤ t) (htr : t < r) (hr : r ≤ π / 2)
    (hu : 0 < ovalGap K z (θ + σ * r)) :
    ρ * sin (r - t) ≤ ovalGap K z (θ + σ * t) := by
  have hrπ : r < π := by linarith [Real.pi_pos]
  have hr0 := Real.sin_pos_of_pos_of_lt_pi (ht.trans_lt htr) hrπ
  have ht0 := Real.sin_nonneg_of_nonneg_of_le_pi ht (htr.trans hrπ).le
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr htr.le)
    ((sub_le_self r ht).trans hrπ.le)
  apply le_ovalGap hne
  intro y hy
  apply le_of_mul_le_mul_left _ hr0
  calc
    sin r * (ρ * sin (r - t)) ≤ 1 * (ρ * sin (r - t)) :=
      mul_le_mul_of_nonneg_right (Real.sin_le_one _) (mul_nonneg hρ.le hs)
    _ = sin (r - t) * ρ + sin t * 0 := by ring
    _ ≤ sin (r - t) * lineProjection θ (z - y) +
        sin t * lineProjection (θ + σ * r) (z - y) :=
      add_le_add (mul_le_mul_of_nonneg_left (hθ.trans (ovalGap_le hK hy _ _)) hs)
        (mul_le_mul_of_nonneg_left (hu.le.trans (ovalGap_le hK hy _ _)) ht0)
    _ = _ := (oval_proj_sin hσ _ _ _ _).symm

theorem le_ovalAngleEnd {u : ℝ → ℝ} (ht : t ∈ Icc 0 (π / 2)) (hu : 0 < u t) :
    t ≤ ovalAngleEnd u :=
  le_csSup ⟨π / 2, fun _ h => h.1.2⟩ ⟨ht, hu⟩

/-- A linear lower bound on the entire positive arc. The endpoint need
not itself be a positive direction. -/
theorem ovalGap_angle_lower (hK : IsCompact K) (hne : K.Nonempty)
    (hρ : 0 < ρ) (hθ : ρ ≤ ovalGap K z θ) (hσ : σ = 1 ∨ σ = -1)
    (ht : 0 ≤ t) (hu : 0 < ovalGap K z (θ + σ * t)) :
    2 * ρ / π * (ovalAngleEnd (fun s => ovalGap K z (θ + σ * s)) - t) ≤
      ovalGap K z (θ + σ * t) := by
  have hc : 0 < 2 * ρ / π := by positivity
  rw [← le_div_iff₀' hc, sub_le_iff_le_add]
  apply csSup_le
  · refine ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
    simpa using hρ.trans_le hθ
  intro r hr
  rw [← sub_le_iff_le_add, le_div_iff₀' hc]
  rcases le_or_gt r t with hrt | htr
  · exact (mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr hrt)).trans hu.le
  calc
    2 * ρ / π * (r - t) = ρ * (2 / π * (r - t)) := by ring
    _ ≤ ρ * sin (r - t) := mul_le_mul_of_nonneg_left
      (Real.mul_le_sin (sub_nonneg.mpr htr.le) ((sub_le_self r ht).trans hr.1.2)) hρ.le
    _ ≤ _ := ovalGap_sin_lower hK hne hρ hθ hσ ht htr hr.1.2 hr.2

#print axioms exists_ovalGap_normal
#print axioms ovalGap_sin_lower
#print axioms le_ovalAngleEnd
#print axioms ovalGap_angle_lower

end Wigner.Fock
