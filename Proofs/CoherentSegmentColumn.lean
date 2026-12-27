module
public import CoherentCutoffDeriv
public import PolynomialRidgeWave
public import CoherentCollarTail

@[expose] public section

/-! The exponential column estimate in bp:localization for the actual segment profile. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Metric Wigner.Fock Wigner.Strip.Interior

variable {h : ℝ} (hh : 0 < h)

theorem ovalCorrection_column_of_local_series {j : ℝ × ℝ → ℝ} {M d : ℝ}
    (hj : Measurable j) (hb : ∀ p, |j p| ≤ M) {z : ℂ} (hd : 0 < d) (hs : h ≤ d^2/64)
    {a : ℝ → ℕ → ℂ} (hcoeff : ∀ t n, ‖a t n‖ ≤ M / d^n)
    (hsum : ∀ t x, |x - lineProjection t z| < d →
      HasSum (fun n => a t n * ((x - lineProjection t z : ℝ):ℂ)^n) (j (t,x) : ℂ))
    (hz : ∀ᶠ y in 𝓝 z, (meanRidge j y).re = 0) :
    ‖ovalCorrection hh hj hb (coherentState hh z)‖ ≤ 2*M*exp (-(d^2/(256*h))) := by
  have hm := ridgeTaylor_measurable z (ridgeTaylor_coeff_measurable hd hb hcoeff hsum hj)
  have hr := ridgeTaylor_error hd hb hcoeff hsum
  have hc := ridgeTaylor_mean_zero hd hb hcoeff hsum hj hz
  refine ovalCorrection_column_exp_of_cancel hh hj hb z hd hs (P := ridgeTaylor z a)
    (fun l _ _ => (hm l).comp (measurable_const.prodMk measurable_id)) (fun l _ => hr l) ?_
  intro l _ g
  obtain ⟨B,hB⟩ := polynomial_growth_of_remainder hd hb (hr l)
  exact polynomial_ridge_wave_cancel hh g (hm l) hB (hc l) (coherentState hh z)

/-- Combine the unblurred and coherent tail estimates at the same physical center. -/
theorem ovalError_column_of_local_series {j : ℝ × ℝ → ℝ} {M d : ℝ}
    (hj : Measurable j) (hb : ∀ p, |j p| ≤ M) {z : ℂ} (hd : 0 < d) (hs : h ≤ d^2/64)
    {a : ℝ → ℕ → ℂ} (hcoeff : ∀ t n, ‖a t n‖ ≤ M / d^n)
    (hsum : ∀ t x, |x - lineProjection t z| < d →
      HasSum (fun n => a t n * ((x - lineProjection t z : ℝ):ℂ)^n) (j (t,x) : ℂ))
    (hz : ∀ w, ‖w-z‖ < d → (meanRidge j w).re = 0) :
    ‖ovalError hh hj hb (coherentState hh z)‖ ≤ (2*M + M*√2)*exp (-(d^2/(256*h))) := by
  have hnear : ∀ᶠ y in 𝓝 z, (meanRidge j y).re = 0 := by
    filter_upwards [ball_mem_nhds z hd] with y hy
    exact hz y (by rw [← dist_eq_norm]; exact mem_ball.mp hy)
  have h₁ := ovalCorrection_column_of_local_series hh hj hb hd hs hcoeff hsum hnear
  have h₂ := trimmedOp_collar_tail hh hj hb hd.le z hz
  have hM := (abs_nonneg _).trans (hb (0,0))
  have hcmp : exp (-(d^2/(8*h))) ≤ exp (-(d^2/(256*h))) := by
    apply exp_le_exp.mpr
    exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))
  change ‖ovalCorrection hh hj hb (coherentState hh z) -
    trimmedOp hh hj hb (coherentState hh z)‖ ≤ _
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add h₁
    (h₂.trans (mul_le_mul_of_nonneg_left hcmp (by positivity))))

variable {K : Set ℂ} {R δ ε ρ : ℝ} {l u : ℝ → ℝ} {G : ℝ → ℂ → ℂ} {χ : ℝ → ℝ}

theorem SegmentJointCharts.mono {r r' : ℝ} (charts : SegmentJointCharts K r l u G)
    (hr : r' ≤ r) : SegmentJointCharts K r' l u G := by
  intro t
  obtain ⟨U,V,g,a,b,hU,ho,hV,hg,ha,hb,ma,mb,ht,hx,he⟩ := charts t
  exact ⟨U,V,g,a,b,hU,ho,hV,hg,ha,hb,ma,mb,ht,
    fun y hy => (closedBall_subset_closedBall hr).trans (hx y hy),he⟩

variable (hk : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hc : ∀ t, ∃ V W, SegmentRampChart R δ ε V W K t (l t) (u t) (G t))
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t))
    (hper : Function.Periodic G (2*π)) (hρ : 0 < ρ) (hδ : 3*ρ ≤ δ)
    (charts : SegmentJointCharts K (3*ρ) l u G)
    (hχ : ∀ v, χ v ∈ Icc (0:ℝ) 1) (hone : ∀ v ∈ Icc (0:ℝ) (2*ρ), χ v = 1)
    (hcut : ∀ v, 3*ρ ≤ v → χ v = 0) (hm : Measurable χ)

include hk hint charts hcut hm in
theorem ovalGamma_segment_measurable : Measurable (ovalFamilyGamma K l u G χ) :=
  ovalFamilyGamma_measurable hk hm hcut (charts.continuousOn_real hk (hint.mono interior_subset))

include hk hconv hint hc hp hper hρ hδ charts hχ hone hcut hm in
/-- Uniform exponential bound on the entire closed collar from segment charts,
the measured projection intervals and a cutoff. The mean and both column
estimates are derived here for this symbol. -/
theorem ovalGamma_segment_column (hsmall : h ≤ ρ^2 / 64) {z : ℂ} (hz : infDist z K ≤ ρ) :
    let M := segmentInteriorBound R δ ε
    let hj := ovalGamma_segment_measurable hk hint charts hcut hm
    let hb := ovalGamma_segment_bound hc hp hδ hχ hcut
    ‖ovalError hh hj hb (coherentState hh z)‖ ≤ (2*M + M*√2)*exp (-(ρ^2/(256*h))) := by
  intro M hj hb
  have hδ' : ρ ≤ δ := by linarith
  obtain ⟨a,hcoeff,hsum⟩ := ovalGamma_segment_taylor hc hp hk (hint.mono interior_subset)
    hρ hδ' hone hz
  apply ovalError_column_of_local_series hh hj hb hρ hsmall hcoeff hsum
  intro w hw
  apply ovalGamma_segment_collar_zero_of_charts hk hconv hint hc hp hper hρ hδ'
    (charts.mono (by linarith)) hone
  rw [← dist_eq_norm] at hw
  exact infDist_le_infDist_add_dist.trans_lt (by linarith)

#print axioms ovalCorrection_column_of_local_series
#print axioms ovalError_column_of_local_series
#print axioms ovalGamma_segment_column
end Wigner.Oval
