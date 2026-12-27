module
public import MomentUnique
public import Axis
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace Flandrin
open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section
def expCoord (t : ℝ) : Icc (0:ℝ) 1 :=
  ⟨Real.exp (-max t 0), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩
theorem expCoord_continuous : Continuous expCoord := by unfold expCoord; fun_prop
theorem compact_factor (g : ℝ → ℝ) (hg : Continuous g) (hc : HasCompactSupport g) :
    ∃ G : C(Icc (0:ℝ) 1,ℝ), ∀ t:ℝ,0≤t → G (expCoord t)=g t := by
  obtain ⟨m,hm⟩ := hc.bddAbove
  let M := m+1
  have hzero (t : ℝ) (ht : M ≤ t) : g t=0 := by
    by_contra hn
    have hmt := hm (subset_closure (show t ∈ Function.support g from hn))
    dsimp [M] at ht; linarith
  let Gfun (x:Icc (0:ℝ) 1) := g (-Real.log (max (x:ℝ) (Real.exp (-M))))
  have hG : Continuous Gfun := by
    apply hg.comp
    apply Continuous.neg
    apply Continuous.log (by fun_prop)
    intro x
    exact (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)).ne'
  use ⟨Gfun,hG⟩
  intro t ht
  change g (-Real.log (max (Real.exp (-max t 0)) (Real.exp (-M)))) = g t
  rw [max_eq_left ht]
  by_cases h:t≤M
  · rw [max_eq_left (Real.exp_le_exp.mpr (neg_le_neg h)),Real.log_exp,neg_neg]
  · rw [max_eq_right (Real.exp_le_exp.mpr (neg_le_neg (le_of_not_ge h))),Real.log_exp,neg_neg,
      hzero M le_rfl,hzero t (le_of_not_ge h)]
/-- Positive-half-line Laplace uniqueness using only the positive integer
samples. The one exponentially damped integrability hypothesis allows general
signed responses without assuming a transform library or pointwise analyticity. -/
theorem laplace_integer_ae {f : ℝ → ℝ}
    (hf : Integrable (fun t => Real.exp (-t)*f t) posAxis)
    (hm : ∀ n:ℕ,(∫ t, Real.exp (-(((n:ℝ)+1)*t))*f t ∂posAxis)=0) :
    ∀ᵐ t ∂posAxis, f t=0 := by
  let h (t:ℝ) := Real.exp (-t)*f t
  letI : IsLocallyFiniteMeasure posAxis := by unfold posAxis; infer_instance
  have hp : ∀ᵐ t ∂posAxis, 0<t := ae_restrict_mem measurableSet_Ioi
  have hM (n:ℕ) : (∫ t,(expCoord t:ℝ)^n*h t ∂posAxis)=0 := by
    refine Eq.trans ?_ (hm n)
    apply integral_congr_ae
    filter_upwards [hp] with t ht
    change Real.exp (-max t 0)^n*(Real.exp (-t)*f t)=_
    rw [max_eq_left ht.le,←Real.exp_natCast_mul,←mul_assoc,←Real.exp_add]
    congr 2; ring
  have hK : ∀ᵐ t ∂posAxis,h t=0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
    intro g hg hc
    obtain ⟨G,hG⟩ := compact_factor g hg.continuous hc
    refine Eq.trans ?_ (compact_moment_tests posAxis expCoord expCoord_continuous.measurable h hf hM G)
    apply integral_congr_ae
    filter_upwards [hp] with t ht
    change g t * h t = G (expCoord t)*h t
    rw [hG t ht.le]
  filter_upwards [hK] with t ht
  exact (mul_eq_zero.mp ht).resolve_left (Real.exp_ne_zero _)
#print axioms laplace_integer_ae
end
end Flandrin
