module
public import OvalNearDiskJump
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

/-! Quantitative gauge and area estimates on a convex body between two disks.
The only input regularity is convexity. -/
noncomputable section
namespace Wigner.Oval.BoundaryQuotient
open Real Set Filter Topology MeasureTheory Metric
open scoped NNReal Pointwise

variable {δ : ℝ} {K : Set ℂ}

/-- The physical radius as a function of direction on the unit circle. -/
def diskRadius (K : Set ℂ) (u : ℂ) := (gauge K u)⁻¹

/-- Pull a directional radius back to real angles. -/
def profile (r : ℂ → ℝ) (t : ℝ) := r (Complex.exp (t * Complex.I))

theorem near_disk_area (hδ : δ ≤ 1/4) (ho : K ⊆ closedBall 0 (1+δ)) :
    √(volume.real K / π) ≤ 5/4 := by
  have hh : K ⊆ closedBall 0 (5/4) := ho.trans (closedBall_subset_closedBall (by linarith))
  have hm := measureReal_mono (μ := volume) hh measure_closedBall_lt_top.ne
  rw [Measure.real,Measure.real,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.coe_toReal, NNReal.coe_real_pi] at hm
  exact Real.sqrt_le_iff.mpr ⟨by positivity,(div_le_iff₀ pi_pos).mpr hm⟩

private theorem gauge_bounds (hδ : 0 < δ) (hi : ball 0 1 ⊆ K)
    (ho : K ⊆ closedBall 0 (1+δ)) {u : ℂ} (hu : ‖u‖ = 1) :
    1/(1+δ) ≤ gauge K u ∧ gauge K u ≤ 1 := by
  have hn : K ∈ 𝓝 (0:ℂ) := mem_of_superset (ball_mem_nhds _ zero_lt_one) hi
  have h := le_gauge_of_subset_closedBall (x := u) (absorbent_nhds_zero hn)
    (by positivity) ho
  have h' := gauge_mono (absorbent_ball_zero zero_lt_one) hi u
  rw [gauge_unit_ball,hu] at h'
  exact ⟨by rwa [hu] at h,h'⟩

private theorem gauge_lip (hc : Convex ℝ K) (hi : ball 0 1 ⊆ K) :
    LipschitzWith 1 (gauge K) := by
  simpa using hc.lipschitzWith_gauge (r := 1) zero_lt_one hi

theorem diskRadius_bounds (hδ : 0 < δ) (hi : ball 0 1 ⊆ K)
    (ho : K ⊆ closedBall 0 (1+δ)) {u : ℂ} (hu : ‖u‖ = 1) :
    diskRadius K u ∈ Icc 1 (1+δ) := by
  obtain ⟨hl,hr⟩ := gauge_bounds hδ hi ho hu
  have hp : 0 < gauge K u := lt_of_lt_of_le (by positivity) hl
  rw [diskRadius,← one_div]
  exact ⟨(le_div_iff₀ hp).mpr (by linarith),(div_le_iff₀ hp).mpr
    ((div_le_iff₀' (by positivity : 0 < 1 + δ)).mp hl)⟩

theorem diskRadius_continuous (hδ : 0 < δ) (hc : Convex ℝ K) (hi : ball 0 1 ⊆ K)
    (ho : K ⊆ closedBall 0 (1+δ)) : ContinuousOn (diskRadius K) {u | ‖u‖ = 1} := by
  refine (gauge_lip hc hi).continuous.continuousOn.inv₀ ?_
  intro u hu
  exact (lt_of_lt_of_le (by positivity) (gauge_bounds hδ hi ho hu).1).ne'

/-- The reciprocal gauge on the circle gives precisely the physical mask. -/
theorem diskRadius_mask (hδ : 0 < δ) (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : ball 0 1 ⊆ K) (ho : K ⊆ closedBall 0 (1+δ)) :
    HasRadialMask K (profile (diskRadius K)) := by
  have hn : K ∈ 𝓝 (0:ℂ) := mem_of_superset (ball_mem_nhds _ zero_lt_one) hi
  refine ⟨fun t => zero_le_one.trans
    (diskRadius_bounds hδ hi ho (Complex.norm_exp_ofReal_mul_I t)).1,?_⟩
  intro t x hx
  have hg : 0 < gauge K (Complex.exp (t * Complex.I)) :=
    lt_of_lt_of_le (by positivity) (gauge_bounds hδ hi ho (Complex.norm_exp_ofReal_mul_I t)).1
  rw [circleMap_zero,← Complex.real_smul,← hK.isClosed.closure_eq,
    ← gauge_le_one_iff_mem_closure hc hn,gauge_smul_of_nonneg hx.le,smul_eq_mul]
  rw [hK.isClosed.closure_eq,profile,diskRadius,← one_div,le_div_iff₀ hg]

private theorem reciprocal_diff {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h₁ : x⁻¹ ∈ Icc (1 : ℝ) (5/4)) (h₂ : y⁻¹ ∈ Icc (1 : ℝ) (5/4)) :
    |(x⁻¹)^2 - (y⁻¹)^2| ≤ 4 * |x-y| := by
  have hm : x⁻¹ - y⁻¹ = (y-x) * (x⁻¹ * y⁻¹) := by field_simp
  have hp : x⁻¹ * y⁻¹ ≤ (5/4:ℝ) * (5/4) :=
    mul_le_mul h₁.2 h₂.2 (by positivity) (by positivity)
  have hq : x⁻¹ + y⁻¹ ≤ (5/2:ℝ) := by linarith [h₁.2,h₂.2]
  have h := mul_le_mul hp hq (by positivity) (by positivity)
  rw [sq_sub_sq,hm,abs_mul,abs_mul,abs_sub_comm y x,abs_of_pos (by positivity : 0 < x⁻¹ * y⁻¹),
    abs_of_pos (by positivity : 0 < x⁻¹ + y⁻¹)]
  calc
    _ = ((x⁻¹ * y⁻¹) * (x⁻¹ + y⁻¹)) * |x-y| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

/-- The angular squared profile is 4-Lipschitz uniformly in the body. -/
theorem diskRadius_lipschitz (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (hc : Convex ℝ K)
    (hi : ball 0 1 ⊆ K) (ho : K ⊆ closedBall 0 (1+δ)) :
    LipschitzWith 4 (fun t => profile (diskRadius K) t ^ 2) := by
  let g := fun t : ℝ => gauge K (Complex.exp (t * Complex.I))
  have hg : LipschitzWith 1 g := by
    simpa [g,Function.comp_def,circleMap_zero] using
      (gauge_lip hc hi).comp (lipschitzWith_circleMap (0:ℂ) (1:ℝ))
  have hp (t) : 0 < g t := lt_of_lt_of_le (by positivity)
    (gauge_bounds hδ hi ho (Complex.norm_exp_ofReal_mul_I t)).1
  have hr (t) : (g t)⁻¹ ∈ Icc (1:ℝ) (5/4) :=
    Icc_subset_Icc le_rfl (show 1 + δ ≤ 5/4 by linarith)
      (diskRadius_bounds hδ hi ho (Complex.norm_exp_ofReal_mul_I t))
  apply LipschitzWith.of_dist_le_mul
  intro t u
  have h := hg.dist_le_mul t u
  rw [Real.dist_eq,NNReal.coe_one,one_mul] at h
  rw [Real.dist_eq]
  exact (reciprocal_diff (hp t) (hp u) (hr t) (hr u)).trans
    (by simpa using mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 4 by norm_num))

theorem profile_derivatives {s : ℝ → ℝ} (hs : LipschitzWith 4 s) :
    ∀ᵐ t, DifferentiableAt ℝ s t := by
  let g := fun t => 4*t+s t
  have hg : Monotone g := by
    intro x y hxy
    have h := hs.dist_le_mul x y
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy)] at h
    norm_num at h
    unfold g
    linarith [le_trans (le_abs_self (s x-s y)) h]
  filter_upwards [hg.ae_differentiableAt] with t ht
  have hd : DifferentiableAt ℝ (fun x : ℝ => 4*x) t := by fun_prop
  convert ht.sub hd using 1
  funext x
  simp [g]

#print axioms near_disk_area
#print axioms diskRadius_bounds
#print axioms diskRadius_continuous
#print axioms diskRadius_mask
#print axioms diskRadius_lipschitz
#print axioms profile_derivatives

end Wigner.Oval.BoundaryQuotient
