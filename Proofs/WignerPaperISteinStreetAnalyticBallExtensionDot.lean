module

public import WignerPaperISteinStreetAnalyticDirectionalWitnessDot
public import WignerSteinStreetActualMinorAmbientSublevelDot
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff

namespace Wigner.SupplementPV.AnalyticWordControlDot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Genuine local equality on an open neighborhood transfers every actual
ordinary line derivative. No global equality or analytic continuation of
either original function is needed. -/
theorem actual_line_derivative_eq_of_eqOn_open_dot {f g : E → ℝ}
    {U : Set E} (hU : IsOpen U) (hfg : EqOn f g U) {x : E} (hx : x ∈ U)
    (n : ℕ) (v : E) :
    analyticLineDerivativeDot n f x v = analyticLineDerivativeDot n g x v := by
  have hl : Continuous (fun t : ℝ => x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have he : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • v ∈ U :=
    hl.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hx)
  have hline : (fun t : ℝ => f (x + t • v)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => g (x + t • v)) := by
    filter_upwards [he] with t ht
    exact hfg ht
  exact Filter.EventuallyEq.iteratedDeriv_eq n hline

/-- The exact already native real line-jet identities for a globally
smooth function. This is a receiver of those identities, not an analytic
assumption or an additional differentiation theorem. -/
theorem smooth_line_derivative_eq_diagonal_dot (f : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (x v : E) :
    analyticLineDerivativeDot n f x v =
      iteratedFDeriv ℝ n f x (fun _ : Fin n => v) := by
  unfold analyticLineDerivativeDot
  rw [WignerPaperISteinStreet.line_iteratedDeriv_ordered_dot f hf,
    WignerPaperISteinStreet.orderedDirectionJet_iteratedFDeriv_dot f hf]
  simp
  exact congrArg (fun k => iteratedFDeriv ℝ k f x (fun _ => v)) (show (List.replicate n v).length = n by simp)

variable [FiniteDimensional ℝ E]

/-- Actual globally smooth extension of the scalar analytic function on
one smaller closed ball. The larger bump support is wholly inside the
original analytic domain; outside its support the extension is locally
zero. Thus the native global-smooth sublevel lemma applies legitimately. -/
theorem analytic_ball_actual_smooth_extension_dot (f : E → ℝ) {U : Set E}
    (hf : AnalyticOnNhd ℝ f U) {x : E} {r s : ℝ}
    (hr : 0 < r) (hrs : r < s) (hU : closedBall x s ⊆ U) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ EqOn f g (closedBall x r) := by
  let b : ContDiffBump x := ⟨r,s,hr,hrs⟩
  let g : E → ℝ := fun y => b y * f y
  have hts : tsupport (b : E → ℝ) ⊆ U := by
    rw [b.tsupport_eq]
    exact hU
  refine ⟨g,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ U
    · exact b.contDiffAt.mul (hf y hy).contDiffAt
    · have hnot : y ∉ tsupport (b : E → ℝ) := fun h => hy (hts h)
      have hclosed : IsClosed (tsupport (b : E → ℝ)) := isClosed_closure
      have hnear : (tsupport (b : E → ℝ))ᶜ ∈ 𝓝 y :=
        hclosed.isOpen_compl.mem_nhds hnot
      have heq : g =ᶠ[𝓝 y] (0 : E → ℝ) := by
        filter_upwards [hnear] with z hz
        have hb : b z = 0 := by
          by_contra hn
          exact hz ((subset_tsupport (b : E → ℝ)) hn)
        change b z * f z = 0
        rw [hb,zero_mul]
      exact (contDiffAt_const : ContDiffAt ℝ ∞ (0 : E → ℝ) y).congr_of_eventuallyEq heq
  · intro y hy
    change f y = b y * f y
    rw [b.one_of_mem_closedBall hy,one_mul]

/-- The finite-type separation arithmetic with arbitrary order bound N.
Using exponent N+1 retains the order-zero case even for N=0. -/
theorem finite_type_general_power_choice_dot {c lam : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hlamc : lam ≤ c/2)
    {n N : ℕ} (hn : n ≤ N) :
    (2 / ((2+2/c)*lam))^n * lam^(N+1) < c := by
  let a := 2+2/c
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : 2/a ≤ 1 := (div_le_iff₀ ha).2 (by
    dsimp [a]
    linarith [div_pos (by norm_num : 0 < (2 : ℝ)) hc])
  have haC : 2/a < c := by
    apply (div_lt_iff₀ ha).2
    rw [show c*a=2*c+2 by dsimp [a];field_simp [hc.ne']]
    linarith
  have h2 : 0 ≤ 2/a := by positivity
  by_cases h0 : n = 0
  · subst n
    rw [pow_zero,one_mul]
    exact (pow_le_of_le_one hlam.le hlam1 (Nat.succ_ne_zero N)).trans_lt (by linarith)
  · have heq : (2/(a*lam))^n*lam^(N+1) = (2/a)^n*lam^(N+1-n) := by
      calc
        _ = ((2/a)/lam)^n*(lam^n*lam^(N+1-n)) := by
          rw [div_mul_eq_div_div,←pow_add,show n+(N+1-n)=N+1 by omega]
        _ = _ := by rw [div_pow];field_simp [hlam.ne']
    change (2/(a*lam))^n*lam^(N+1)<c
    rw [heq]
    exact (mul_le_of_le_one_right (pow_nonneg h2 _) (pow_le_one₀ hlam.le hlam1)).trans_lt
      ((pow_le_of_le_one h2 ha1 h0).trans_lt haC)

#print axioms actual_line_derivative_eq_of_eqOn_open_dot
#print axioms smooth_line_derivative_eq_diagonal_dot
#print axioms analytic_ball_actual_smooth_extension_dot
#print axioms finite_type_general_power_choice_dot

end Wigner.SupplementPV.AnalyticWordControlDot
