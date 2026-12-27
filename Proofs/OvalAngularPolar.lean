module
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-! Recovering a regular polar boundary parametrization from an analytic
scaled square of the physical radius. -/
noncomputable section
namespace Wigner.Oval
open Real Filter Topology Set

variable {r : ℝ → ℝ} {a κ : ℝ} {K : Set ℂ}

/-- The positive square root of a real analytic germ with positive value. -/
theorem angular_sqrt_analyticAt {f : ℝ → ℝ}
    (hf : AnalyticAt ℝ f a) (ha : 0 < f a) :
    AnalyticAt ℝ (fun t => √(f t)) a := by
  apply ((hf.log ha).div_const (c := 2)).rexp'.congr
  filter_upwards [hf.continuousAt.tendsto.eventually (lt_mem_nhds ha)] with t ht
  rw [exp_half,exp_log ht]

/-- Remove the positive scale and recover the original nonnegative radius. -/
theorem angular_radius_analyticAt
    (hκ : 0 < κ) (hr : ∀ t, 0 ≤ r t) (ha : 0 < r a)
    (hs : AnalyticAt ℝ (fun t => κ * r t ^ 2) a) :
    AnalyticAt ℝ r a := by
  have hsq : AnalyticAt ℝ (fun t => r t ^ 2) a := by
    simpa only [mul_div_cancel_left₀ _ hκ.ne'] using (hs.div_const (c := κ))
  apply (angular_sqrt_analyticAt hsq (sq_pos_of_pos ha)).congr
  exact Eventually.of_forall fun t => sqrt_sq (hr t)

/-- Velocity of the physical ray endpoint, including the angular term. -/
theorem angular_polar_deriv (hr : DifferentiableAt ℝ r a) :
    HasDerivAt (fun t => circleMap 0 (r t) t)
      ((↑(deriv r a) + ↑(r a) * Complex.I) * Complex.exp (a * Complex.I)) a := by
  have hE := (((hasDerivAt_id' a).ofReal_comp).mul_const Complex.I).cexp
  have hD := hr.hasDerivAt.ofReal_comp.fun_mul hE
  simp only [circleMap_zero,Complex.ofReal_one,one_mul] at hD ⊢
  rw [add_mul,mul_assoc (↑(r a) : ℂ),mul_comm Complex.I]
  exact hD

/-- The normalized polar curve is analytic with nonzero velocity. -/
theorem angular_polar_regular (hr : AnalyticAt ℝ r a) (ha : 0 < r a) :
    AnalyticAt ℝ (fun t => circleMap 0 (r t) t) a ∧
      deriv (fun t => circleMap 0 (r t) t) a ≠ 0 := by
  constructor
  · have hE : AnalyticAt ℝ Complex.exp ((a : ℂ) * Complex.I) :=
      analyticAt_cexp.restrictScalars
    have hI : AnalyticAt ℝ (fun t : ℝ => (t : ℂ) * Complex.I) a :=
      (Complex.ofRealCLM.analyticAt a).fun_mul analyticAt_const
    simp only [circleMap_zero]
    exact ((Complex.ofRealCLM.analyticAt _).fun_comp hr).fun_mul 
      (hE.fun_comp (f := fun t : ℝ => (t : ℂ) * Complex.I) hI)
  · rw [(angular_polar_deriv hr.differentiableAt).deriv]
    apply mul_ne_zero _ (Complex.exp_ne_zero _)
    intro he
    have hi := congrArg Complex.im he
    simp at hi
    exact ha.ne' hi

/-- A positive radial endpoint belongs to the frontier. The second
hypothesis is exactly the ray membership clause of the radial mask. -/
theorem angular_polar_mem_frontier (ha : 0 < r a)
    (hm : ∀ t x : ℝ, 0 < x → (circleMap 0 x t ∈ K ↔ x ≤ r t)) :
    circleMap 0 (r a) a ∈ frontier K := by
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure ((hm a (r a) ha).mpr le_rfl),?_⟩
  have hc : Continuous (fun x : ℝ => circleMap 0 x a) := by
    simp only [circleMap_zero]
    exact Complex.continuous_ofReal.mul continuous_const
  apply mem_closure_of_tendsto
    (hc.continuousAt.continuousWithinAt (s := Ioi (r a)))
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact fun h => (not_le_of_gt hx) ((hm a x (ha.trans hx)).mp h)

/-- The analytic scaled square gives an entire local arc of regular
physical ray endpoints, each on the frontier of the original radial set. -/
theorem angular_polar_frontier (hκ : 0 < κ)
    (hr : ∀ t, 0 ≤ r t) (hm : ∀ t x : ℝ, 0 < x → (circleMap 0 x t ∈ K ↔ x ≤ r t))
    (ha : 0 < r a) (hs : AnalyticAt ℝ (fun t => κ * r t ^ 2) a) :
    AnalyticAt ℝ r a ∧
      ∀ᶠ t in 𝓝 a, AnalyticAt ℝ (fun u => circleMap 0 (r u) u) t ∧
        deriv (fun u => circleMap 0 (r u) u) t ≠ 0 ∧ circleMap 0 (r t) t ∈ frontier K := by
  have h := angular_radius_analyticAt hκ hr ha hs
  refine ⟨h,?_⟩
  filter_upwards [h.eventually_analyticAt,h.continuousAt.tendsto.eventually (lt_mem_nhds ha)]
    with t ht ht'
  obtain ⟨hP,hD⟩ := angular_polar_regular ht ht'
  exact ⟨hP,hD,angular_polar_mem_frontier ht' hm⟩

#print axioms angular_sqrt_analyticAt
#print axioms angular_radius_analyticAt
#print axioms angular_polar_deriv
#print axioms angular_polar_regular
#print axioms angular_polar_mem_frontier
#print axioms angular_polar_frontier
end Wigner.Oval
end
