module
public import SupplementGraphChart

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open NormedSpace Set
open scoped Matrix Matrix.Norms.Operator

theorem chart_arc (hd : 0 < d) {S X : Mat d} (hs : S ∈ Matrix.symplecticGroup (Fin d) ℝ)
    (hx : symplecticDual X = -X)
    (hi : ∀ t ∈ Icc (0:ℝ) 1, IsUnit (NormedSpace.exp (t • X) + 1).det ∧
      IsUnit (S * NormedSpace.exp (t • X) + 1).det) :
    chartLift (S * NormedSpace.exp X) =
      (chartLift (NormedSpace.exp X)).trans (chartLift S) := by
  let A (t : ℝ) := NormedSpace.exp (t • X)
  let B (t : ℝ) := S * A t
  have ha (t : ℝ) : HasDerivAt A (A t * X) t := hasDerivAt_exp_smul_const _ _
  have hb (t : ℝ) : HasDerivAt B (B t * X) t := by
    unfold B
    rw [Matrix.mul_assoc]
    exact (ha t).const_mul _
  have he (v : FockH d) : chartLift (S * NormedSpace.exp X)
      ((chartLift (NormedSpace.exp X)).symm (embed hd v)) = chartLift S (embed hd v) := by
    let f (t : ℝ) := chartLift (B t) ((chartLift (A t)).symm (embed hd v))
    have hv (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : HasDerivAt f 0 t := by
      rw [uIcc_of_le zero_le_one] at ht
      exact quotient_velocity
        (chart_velocity hd (hb t) (fun u => mul_mem hs (symplectic_exp_mul hx u)) (hi t ht).2)
        (chart_velocity hd (ha t) (symplectic_exp_mul hx) (hi t ht).1) v
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f' := fun _ => 0) hv (intervalIntegrable_const)
    have hc : f 1 = f 0 := sub_eq_zero.mp (by simpa using hh.symm)
    simpa [f,B,A,NormedSpace.exp_zero,chart_one] using! hc
  have hm : ∀ u, chartLift (S * NormedSpace.exp X) ((chartLift (NormedSpace.exp X)).symm u)
      = chartLift S u := by
    intro u
    exact congrFun ((embed_dense_range hd).equalizer
      ((chartLift (S * NormedSpace.exp X)).continuous.comp
        (chartLift (NormedSpace.exp X)).symm.continuous) (chartLift S).continuous (funext he)) u
  apply LinearIsometryEquiv.ext
  intro u
  have hh := hm (chartLift (NormedSpace.exp X) u)
  rw [LinearIsometryEquiv.symm_apply_apply] at hh
  exact hh

#print axioms chart_arc
end Flandrin.Graph
