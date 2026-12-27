module
public import WalkPolynomial
public import WalkTruncation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Detecting the upper edge by odd walk statistics

Scalar part of Theorem 7.1 of the bounded planar draft (walk.tex, ad762bdc).
The law is allowed to have an unbounded negative tail. For the Wigner
application one still has to identify its moments with the walk integrals
and prove that the coherent probes see mass above every strict lower
bound on the upper spectral edge.
-/

open MeasureTheory Filter Real Finset
open scoped Topology
noncomputable section
namespace Wigner.Walk
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- An almost sure upper bound gives every finite polynomial test. -/
theorem MomentBound.finite_test (h : MomentBound μ) {b : ℝ}
    (hb : ∀ᵐ x ∂μ, x ≤ b) (n : ℕ) :
    statistic μ n ≤ taylor (2*n^2+1) (n*b) := by
  let f := fun (k : ℕ) (x : ℝ) => ((n : ℝ) * x)^k / (k.factorial : ℝ)
  let s := range (2*n^2+2)
  have hi (k : ℕ) : Integrable (f k) μ := by
    simp only [f, mul_pow]
    exact ((h.integrable_pow k).const_mul _).div_const _
  have hu : Integrable (fun x => ∑ k ∈ s, f k x) μ :=
    integrable_finsetSum _ (fun i _ => hi i)
  have hid : statistic μ n = ∫ x, ∑ k ∈ s, f k x ∂μ := by
    rw [integral_finsetSum _ (fun k _ => hi k)]
    simp only [statistic, s, f, coefficient, mul_pow, integral_div,
      integral_const_mul, mul_div_assoc]
  rw [hid]
  have hle := integral_mono_ae hu (integrable_const (μ := μ) (taylor (2*n^2+1) (n*b)))
    (by
      filter_upwards [hb] with x hx
      exact (odd_strictMono (n^2)).monotone (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n)))
  simpa using hle

/-- Every failed upper bound leaves positive mass strictly beyond it. -/
private theorem mass_above {b : ℝ} (hb : ¬ ∀ᵐ x ∂μ, x ≤ b) :
    ∃ r : ℝ, b < r ∧ 0 < μ.real (Set.Ioi r) := by
  by_contra! hf
  apply hb
  have hall : ∀ᵐ x ∂μ, ∀ q : ℚ, b < (q : ℝ) → x ≤ (q : ℝ) := by
    refine ae_all_iff.mpr fun q => ?_
    by_cases hq : b < (q : ℝ)
    · have hm : μ (Set.Ioi (q : ℝ)) = 0 := by
        by_contra hn
        exact (hf q hq).not_gt (ENNReal.toReal_pos hn (measure_ne_top _ _))
      simp only [hq, true_implies, ae_iff, not_le]
      exact hm
    · simp [hq]
  filter_upwards [hall] with x hx
  by_contra! hxb
  obtain ⟨q,hbq,hqx⟩ := exists_rat_btwn hxb
  exact hqx.not_ge (hx q hbq)

theorem MomentBound.eventually_exp_lt (h : MomentBound μ) (hm : 0 ≤ ∫ x, x ∂μ)
    {b : ℝ} (hb : ¬ ∀ᵐ x ∂μ, x ≤ b) :
    ∀ᶠ n : ℕ in atTop, exp (n*b) < statistic μ n := by
  obtain ⟨r,hr,ha⟩ := mass_above hb
  have hlim : Tendsto (fun n : ℕ => μ.real (Set.Ioi r) * exp (n*(r-b))) atTop atTop :=
    (tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const
      (sub_pos.mpr hr))).const_mul_atTop ha
  filter_upwards [hlim.eventually (eventually_gt_atTop 2), eventually_gt_atTop 0] with n hn hn0
  have hl : μ.real (Set.Ioi r) * exp (n*r) ≤ ∫ x, exp (n*x) ∂μ := by
    rw [← smul_eq_mul, ← setIntegral_const]
    apply le_trans _ (setIntegral_le_integral (s := Set.Ioi r) (h.integrable_exp n)
      (ae_of_all μ (fun x => (exp_pos _).le)))
    exact setIntegral_mono_on (integrable_const _).integrableOn
      (h.integrable_exp n).integrableOn measurableSet_Ioi
      (fun x hx => exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Set.mem_Ioi.mp hx).le (Nat.cast_nonneg n)))
  have hn' : 2 * exp (n*b) < μ.real (Set.Ioi r) * exp (n*r) := by
    rw [mul_sub, exp_sub, ← mul_div_assoc] at hn
    exact (lt_div_iff₀ (exp_pos _)).mp hn
  have hsmall : 1 / (2 : ℝ)^(n^2) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact le_self_pow₀ (by norm_num) (by positivity)
  linarith [h.one_le_integral_exp n hm, (abs_le.mp (h.truncation n)).2]

/-- There is no need for a finite global spectral bound in this direction. -/
theorem MomentBound.eventual_failure (h : MomentBound μ) (hm : 0 ≤ ∫ x, x ∂μ)
    {b : ℝ} (hb : ¬ ∀ᵐ x ∂μ, x ≤ b) :
    ∀ᶠ n : ℕ in atTop, taylor (2*n^2+1) (n*b) < statistic μ n :=
  (h.eventually_exp_lt hm hb).mono fun _ hn => (odd_le_exp _ _).trans_lt hn

theorem MomentBound.tests_iff (h : MomentBound μ) (hm : 0 ≤ ∫ x, x ∂μ) (b : ℝ) :
    (∀ᵐ x ∂μ, x ≤ b) ↔ ∀ n : ℕ, 0 < n → statistic μ n ≤ taylor (2*n^2+1) (n*b) := by
  refine ⟨fun hb n _ => h.finite_test hb n, fun ht => ?_⟩
  by_contra hb
  obtain ⟨n, hn, hp⟩ := ((h.eventual_failure hm hb).and (eventually_gt_atTop 0)).exists
  exact hn.not_ge (ht n hp)

private theorem lower_rate (h : MomentBound μ) (hm : 0 ≤ ∫ x, x ∂μ)
    {b : ℝ} (hb : ¬ ∀ᵐ x ∂μ, x ≤ b) :
    ∀ᶠ n : ℕ in atTop, b < log (statistic μ n) / n := by
  filter_upwards [h.eventually_exp_lt hm hb, eventually_gt_atTop 0] with n hn hn0
  rw [lt_div_iff₀ (Nat.cast_pos.mpr hn0), mul_comm]
  exact (lt_log_iff_exp_lt (h.statistic_pos hn0 hm)).mpr hn

/-- The finite upper edge is specified as the least almost sure upper bound. -/
theorem MomentBound.log_limit (h : MomentBound μ) (hm : 0 ≤ ∫ x, x ∂μ) {M : ℝ}
    (hM : IsLeast {b : ℝ | ∀ᵐ x ∂μ, x ≤ b} M) :
    Tendsto (fun n : ℕ => log (statistic μ n) / n) atTop (𝓝 M) := by
  refine tendsto_order.mpr ⟨fun b hb => lower_rate h hm (fun hu => hb.not_ge (hM.2 hu)), ?_⟩
  intro b hb
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  refine lt_of_le_of_lt ?_ hb
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn), mul_comm]
  exact (log_le_iff_le_exp (h.statistic_pos hn hm)).mpr
    ((h.finite_test hM.1 n).trans (odd_le_exp _ _))

theorem MomentBound.log_limit_unbounded (h : MomentBound μ) (hm : 0 ≤ ∫ x, x ∂μ)
    (hu : ∀ b : ℝ, ¬ ∀ᵐ x ∂μ, x ≤ b) :
    Tendsto (fun n : ℕ => log (statistic μ n) / n) atTop atTop :=
  tendsto_atTop.mpr fun b => (lower_rate h hm (hu b)).mono fun _ hx => hx.le

#print axioms MomentBound.tests_iff
#print axioms MomentBound.eventual_failure
#print axioms MomentBound.log_limit
#print axioms MomentBound.log_limit_unbounded

end Wigner.Walk
