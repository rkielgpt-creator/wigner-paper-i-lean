module
public import CarrierPolar
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

/-!
# Absolute Taylor expansion of the polarized carrier kernel

OUR-ADAPTATION of Ryan Kielhorn's Wigner team proof in
`2026-12-25-wigner-epigraph-infinite-index-rigidity.md` §2 and Paper I,
`unbounded.tex`, lines 324–338. We use the ordinary one-variable Cauchy
estimate twice, on the same smaller circle in each variable. The resulting
geometric majorant gives convergence over all finite subsets of ℕ × ℕ.
-/
noncomputable section
namespace Wigner.NegativeCorrection
open Filter Metric Topology

/-- The order-`i` Taylor coefficient in one variable. -/
def diskCoeff (f : ℂ → ℂ) (c : ℂ) (i : ℕ) : ℂ :=
  (i.factorial : ℂ)⁻¹ * iteratedDeriv i f c

/-- Differentiate first in `z` and then in `w`, dividing by both factorials. -/
def bidiskCoeff (K : ℂ → ℂ → ℂ) (c : ℂ) (i j : ℕ) : ℂ :=
  diskCoeff (fun w => diskCoeff (fun z => K z w) c i) c j

private theorem diskCoeff_bound {f : ℂ → ℂ} {c : ℂ} {r R C : ℝ}
    (hf : DifferentiableOn ℂ f (ball c R)) (hr : 0 < r) (hrR : r < R)
    (hC : ∀ z ∈ sphere c r, ‖f z‖ ≤ C) (i : ℕ) : ‖diskCoeff f c i‖ ≤ C / r ^ i := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i hr
    (hf.diffContOnCl_ball (closedBall_subset_ball hrR)) hC
  rw [diskCoeff, norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (i.factorial : ℝ)⁻¹)).trans ?_
  rw [← mul_div_assoc, inv_mul_cancel_left₀ (by exact_mod_cast Nat.factorial_ne_zero i)]

private theorem analyticAt_first_deriv {K : ℂ → ℂ → ℂ} {p : ℂ × ℂ}
    (h : AnalyticAt ℂ (fun q : ℂ × ℂ => K q.1 q.2) p) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => deriv (fun z => K z q.2) q.1) p := by
  have ha := ((ContinuousLinearMap.apply ℂ ℂ ((1, 0) : ℂ × ℂ)).analyticAt _).comp h.fderiv
  refine ha.congr ?_
  filter_upwards [h.eventually_analyticAt] with q hq
  exact (hq.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq q.1
    ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)) rfl).deriv.symm

private theorem analyticAt_first_iteratedDeriv {K : ℂ → ℂ → ℂ} {p : ℂ × ℂ}
    (h : AnalyticAt ℂ (fun q : ℂ × ℂ => K q.1 q.2) p) (i : ℕ) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => iteratedDeriv i (fun z => K z q.2) q.1) p := by
  induction i with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ i ih =>
    simp only [iteratedDeriv_succ]
    exact analyticAt_first_deriv (K := fun z w => iteratedDeriv i (fun t => K t w) z) ih

private theorem differentiableOn_diskCoeff {K : ℂ → ℂ → ℂ} {c : ℂ} {R : ℝ}
    (h : ∀ w ∈ ball c R, AnalyticAt ℂ (fun q : ℂ × ℂ => K q.1 q.2) (c, w)) (i : ℕ) :
    DifferentiableOn ℂ (fun w => diskCoeff (fun z => K z w) c i) (ball c R) := by
  intro w hw
  have ha := analyticAt_first_iteratedDeriv (K := K) (h w hw) i
  have hb : AnalyticAt ℂ (fun t : ℂ => (c, t)) w := analyticAt_const.prod analyticAt_id
  exact (analyticAt_const.fun_mul (ha.fun_comp hb)).differentiableAt.differentiableWithinAt

/-- On a bidisk of common center `c` and radius `R`, the series of mixed
Taylor coefficients converges unconditionally to the function. -/
theorem hasSum_bidiskCoeff {K : ℂ → ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (h : ∀ z ∈ ball c R, ∀ w ∈ ball c R,
      AnalyticAt ℂ (fun q : ℂ × ℂ => K q.1 q.2) (z, w))
    {z w : ℂ} (hz : ‖z - c‖ < R) (hw : ‖w - c‖ < R) :
    HasSum (fun p : ℕ × ℕ => bidiskCoeff K c p.1 p.2 * (z - c) ^ p.1 * (w - c) ^ p.2)
      (K z w) := by
  obtain ⟨r, hr, hrR⟩ := exists_between (max_lt hz hw)
  obtain ⟨hzr, hwr⟩ := max_lt_iff.mp hr
  have hr₀ : 0 < r := (norm_nonneg _).trans_lt hzr
  have hs : sphere c r ⊆ ball c R := sphere_subset_ball hrR
  have h₁ (v : ℂ) (hv : v ∈ ball c R) :
      DifferentiableOn ℂ (fun u => K u v) (ball c R) := by
    intro u hu
    have ha : AnalyticAt ℂ (fun t : ℂ => (t, v)) u := analyticAt_id.prod analyticAt_const
    exact ((h u hu v hv).fun_comp (f := fun t : ℂ => (t, v)) ha).differentiableAt.differentiableWithinAt
  have h₂ := differentiableOn_diskCoeff (K := K) (h c (mem_ball_self hR))
  obtain ⟨C, hC⟩ := ((isCompact_sphere c r).prod (isCompact_sphere c r)).exists_bound_of_continuousOn
    (f := fun q : ℂ × ℂ => K q.1 q.2)
    (fun q hq => (h q.1 (hs hq.1) q.2 (hs hq.2)).continuousAt.continuousWithinAt)
  have hc (i j : ℕ) : ‖bidiskCoeff K c i j‖ ≤ C / r ^ i / r ^ j := by
    refine diskCoeff_bound (h₂ i) hr₀ hrR ?_ j
    intro v hv
    exact diskCoeff_bound (h₁ v (hs hv)) hr₀ hrR (fun u hu => hC (u, v) ⟨hu, hv⟩) i
  have hs₁ := summable_geometric_of_lt_one (by positivity) ((div_lt_one hr₀).mpr hzr)
  have hs₂ := summable_geometric_of_lt_one (by positivity) ((div_lt_one hr₀).mpr hwr)
  have hs₃ := (hs₁.mul_of_nonneg hs₂ (fun i => pow_nonneg (by positivity) i)
    (fun j => pow_nonneg (by positivity) j)).mul_left C
  have hsum : Summable (fun p : ℕ × ℕ =>
      bidiskCoeff K c p.1 p.2 * (z - c) ^ p.1 * (w - c) ^ p.2) := by
    apply hs₃.of_norm_bounded
    rintro ⟨i, j⟩
    simp only [norm_mul, norm_pow, div_pow]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hc i j) (by positivity : 0 ≤ ‖z - c‖ ^ i))
      (by positivity : 0 ≤ ‖w - c‖ ^ j)).trans ?_
    exact le_of_eq (by ring)
  rw [hsum.hasSum_iff, hsum.tsum_prod]
  refine Eq.trans ?_ (Complex.taylorSeries_eq_on_ball' (mem_ball_iff_norm.mpr hz)
    (h₁ w (mem_ball_iff_norm.mpr hw)))
  refine tsum_congr fun i => ?_
  simp only [mul_right_comm (bidiskCoeff K c i _) ((z - c) ^ i), tsum_mul_right]
  exact congrArg (· * (z - c) ^ i)
    (Complex.taylorSeries_eq_on_ball' (mem_ball_iff_norm.mpr hw) (h₂ i))

variable {F : ℂ → ℂ}

/-- Joint analyticity of the independent-variable expression off the pole. -/
theorem analyticAt_carrierPolar (hF : Differentiable ℂ F) (x : ℝ) {p : ℂ × ℂ}
    (hp : p.1 + p.2 ≠ 0) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => carrierPolar F x q.1 q.2) p := by
  have ha : AnalyticAt ℂ (fun q : ℂ × ℂ => q.1 + q.2) p := analyticAt_fst.fun_add analyticAt_snd
  have hb : AnalyticAt ℂ (fun q : ℂ × ℂ => (x : ℂ) + ((q.1 - q.2) / 2) * Complex.I) p :=
    analyticAt_const.fun_add
      ((analyticAt_fst.fun_sub analyticAt_snd).div_const.fun_mul analyticAt_const)
  exact (ha.fun_mul ((hF.analyticAt _).fun_comp hb)).cexp'.fun_div ha hp

/-- The mixed Taylor coefficients of the carrier at the real point `(b,b)`. -/
def carrierTaylor (F : ℂ → ℂ) (x b : ℝ) (i j : ℕ) : ℂ :=
  bidiskCoeff (carrierPolar F x) b i j

/-- Absolute double Taylor expansion throughout the open bidisk of radius `b`.
The condition on `F` is just that it be entire. -/
theorem hasSum_carrierTaylor (hF : Differentiable ℂ F) (x : ℝ)
    {b : ℝ} (hb : 0 < b) {z w : ℂ} (hz : ‖z - (b : ℂ)‖ < b) (hw : ‖w - (b : ℂ)‖ < b) :
    HasSum (fun p : ℕ × ℕ => carrierTaylor F x b p.1 p.2 *
      (z - (b : ℂ)) ^ p.1 * (w - (b : ℂ)) ^ p.2) (carrierPolar F x z w) := by
  have hpos (u : ℂ) (hu : u ∈ ball (b : ℂ) b) : 0 < u.re := by
    rw [mem_ball_iff_norm, norm_sub_rev] at hu
    have h := (Complex.re_le_norm ((b : ℂ) - u)).trans_lt hu
    rw [Complex.sub_re, Complex.ofReal_re] at h
    linarith
  refine hasSum_bidiskCoeff (K := carrierPolar F x) hb ?_ hz hw
  intro u hu v hv
  apply analyticAt_carrierPolar hF
  intro h
  have hsum := add_pos (hpos u hu) (hpos v hv)
  rw [← Complex.add_re, show u + v = 0 from h, Complex.zero_re] at hsum
  exact lt_irrefl _ hsum

#print axioms hasSum_bidiskCoeff
#print axioms analyticAt_carrierPolar
#print axioms hasSum_carrierTaylor
end Wigner.NegativeCorrection
