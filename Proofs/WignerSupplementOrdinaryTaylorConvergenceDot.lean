module
public import WignerSupplementOrdinaryTaylorCoefficientDot
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The actual ordinary Taylor expansions on a single analytic
ball, simultaneously for all finite derivative orders. A derivative
does not consume a smaller ball. This is the exact convergence
bridge before a normalized frame and a derivative-weighted series
majorant are used. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Filter
open scoped Topology ENNReal BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The actual series for one-variable Taylor coefficients,
on the same ball as the original analytic expansion. -/
theorem ordinaryTaylorCoeff_hasSum_onBall_dot (f : ℝ → E)
    (p : FormalMultilinearSeries ℝ ℝ E) (r : ℝ≥0∞)
    (hf : HasFPowerSeriesOnBall f p 0 r) (x : ℝ) (hx : x ∈ Metric.eball 0 r) :
    HasSum (fun n : ℕ => x^n • ordinaryTaylorCoeffDot f n) (f x) := by
  have h := hf.hasSum_iteratedFDeriv hx
  simp only [zero_add] at h
  convert h using 1
  funext n
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  simp only [ordinaryTaylorCoeffDot,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    smul_smul,mul_comm]

/-- All finite iterated ordinary derivatives retain the entire
original analytic radius. This uses the actual Fréchet derivative
series and a continuous-linear evaluation at 1, not analytic
germ existence separately at each derivative order. -/
theorem iteratedDeriv_hasFPowerSeriesOnBall_sameRadius_dot (f : ℝ → E)
    (p : FormalMultilinearSeries ℝ ℝ E) (r : ℝ≥0∞)
    (hf : HasFPowerSeriesOnBall f p 0 r) (m : ℕ) :
    ∃ q : FormalMultilinearSeries ℝ ℝ E,
      HasFPowerSeriesOnBall (iteratedDeriv m f) q 0 r := by
  induction m with
  | zero => exact ⟨p,by simpa only [iteratedDeriv_zero] using hf⟩
  | succ m ih =>
    obtain ⟨q,hq⟩ := ih
    let L : (ℝ →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (1:ℝ)
    refine ⟨L.compFormalMultilinearSeries q.derivSeries,?_⟩
    rw [iteratedDeriv_succ]
    exact L.comp_hasFPowerSeriesOnBall hq.fderiv

omit [CompleteSpace E] in
/-- The exact rising factorial coefficient of a derivative,
with the original ordinary Taylor coefficients. -/
theorem ordinaryTaylorCoeff_iteratedDeriv_dot (f : ℝ → E) (m n : ℕ) :
    ordinaryTaylorCoeffDot (iteratedDeriv m f) n =
      (((n+m).factorial:ℝ)/(n.factorial:ℝ)) • ordinaryTaylorCoeffDot f (n+m) := by
  have h : iteratedDeriv n (iteratedDeriv m f) = iteratedDeriv (n+m) f := by
    simp only [iteratedDeriv_eq_iterate,Function.iterate_add_apply]
  rw [ordinaryTaylorCoeffDot,h,ordinaryTaylorCoeffDot,smul_smul]
  congr 1
  have hn : (n.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hm : ((n+m).factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n+m))
  field_simp [hn,hm]

/-- Every finite derivative has its ordinary rising-factorial
series on one and the same analytic ball. -/
theorem iteratedDeriv_ordinaryTaylorCoeff_hasSum_onBall_dot (f : ℝ → E)
    (p : FormalMultilinearSeries ℝ ℝ E) (r : ℝ≥0∞)
    (hf : HasFPowerSeriesOnBall f p 0 r) (x : ℝ) (hx : x ∈ Metric.eball 0 r) (m : ℕ) :
    HasSum (fun n : ℕ => (x^n * (((n+m).factorial:ℝ)/(n.factorial:ℝ))) •
      ordinaryTaylorCoeffDot f (n+m)) (iteratedDeriv m f x) := by
  obtain ⟨q,hq⟩ := iteratedDeriv_hasFPowerSeriesOnBall_sameRadius_dot f p r hf m
  have h := ordinaryTaylorCoeff_hasSum_onBall_dot (iteratedDeriv m f) q r hq x hx
  simpa only [ordinaryTaylorCoeff_iteratedDeriv_dot,smul_smul] using h

/-- One positive radius, chosen before the derivative order. -/
theorem iteratedDeriv_ordinaryTaylorCoeff_hasSum_analytic_dot (f : ℝ → E)
    (hf : AnalyticAt ℝ f 0) :
    ∃ r : ℝ≥0∞, 0 < r ∧ ∀ x : ℝ, x ∈ Metric.eball 0 r → ∀ m : ℕ,
      HasSum (fun n : ℕ => (x^n * (((n+m).factorial:ℝ)/(n.factorial:ℝ))) •
        ordinaryTaylorCoeffDot f (n+m)) (iteratedDeriv m f x) := by
  obtain ⟨p,r,hp⟩ := hf
  exact ⟨r,hp.r_pos,fun x hx m =>
    iteratedDeriv_ordinaryTaylorCoeff_hasSum_onBall_dot f p r hp x hx m⟩

/-- The rising factorial is bounded by a polynomial of degree
equal to the fixed differentiation order. -/
theorem ordinaryTaylor_risingFactorial_le_dot (n m : ℕ) :
    ((n+m).factorial:ℝ)/(n.factorial:ℝ) ≤ (((n:ℝ)+1)*((m:ℝ)+1))^m := by
  have hn : 0 < (n.factorial:ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  induction m with
  | zero => simp [hn.ne']
  | succ m ih =>
    have hA : 0 ≤ ((n:ℝ)+1)*((m:ℝ)+1) := by positivity
    have hB : 0 ≤ ((n:ℝ)+1)*(((m+1:ℕ):ℝ)+1) := by positivity
    have hAB : ((n:ℝ)+1)*((m:ℝ)+1) ≤
        ((n:ℝ)+1)*(((m+1:ℕ):ℝ)+1) := by
      push_cast
      nlinarith
    have hC : ((n+m+1:ℕ):ℝ) ≤ ((n:ℝ)+1)*(((m+1:ℕ):ℝ)+1) := by
      push_cast
      nlinarith [mul_nonneg (show 0 ≤ (n:ℝ) by positivity) (show 0 ≤ (m:ℝ) by positivity)]
    calc
      _ = ((n+m+1:ℕ):ℝ) * (((n+m).factorial:ℝ)/(n.factorial:ℝ)) := by
        rw [show n+(m+1)=n+m+1 by omega,Nat.factorial_succ,Nat.cast_mul,mul_div_assoc]
      _ ≤ (((n:ℝ)+1)*(((m+1:ℕ):ℝ)+1)) * (((n:ℝ)+1)*((m:ℝ)+1))^m :=
        mul_le_mul hC ih (by positivity) hB
      _ ≤ (((n:ℝ)+1)*(((m+1:ℕ):ℝ)+1)) *
          (((n:ℝ)+1)*(((m+1:ℕ):ℝ)+1))^m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA hAB _) hB
      _ = _ := by rw [pow_succ]; ring

#print axioms ordinaryTaylorCoeff_hasSum_onBall_dot
#print axioms iteratedDeriv_hasFPowerSeriesOnBall_sameRadius_dot
#print axioms ordinaryTaylorCoeff_iteratedDeriv_dot
#print axioms iteratedDeriv_ordinaryTaylorCoeff_hasSum_onBall_dot
#print axioms iteratedDeriv_ordinaryTaylorCoeff_hasSum_analytic_dot
#print axioms ordinaryTaylor_risingFactorial_le_dot
end Wigner.SupplementPV.AnalyticWordControlDot
