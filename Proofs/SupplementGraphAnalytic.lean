module
public import SupplementGraphCoherentWave
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

theorem exp_length {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : Phase d => Real.exp (-c*lengthSq x)) := by
  have hu := Integrable.fintype_prod (μ := fun _ : JIx d => volume)
    (f := fun _ (x : ℝ) => Real.exp (-c*x^2)) (fun _ => integrable_exp_neg_mul_sq hc)
  apply hu.congr
  exact Eventually.of_forall fun x => by
    change (∏ i, Real.exp (-c * x i^2)) = Real.exp (-c * lengthSq x)
    rw [lengthSq,dotProduct,Finset.mul_sum,Real.exp_sum]
    simp only [sq]

theorem gauss_entire {F : Phase d → ℂ → ℂ} (hf : Continuous (Function.uncurry F))
    (hd : ∀ x, Differentiable ℂ (F x)) (hi : ∀ t, Integrable (fun x => F x t))
    {H : ℂ → ℝ} (hh : Continuous H)
    (hb : ∀ x t, ‖F x t‖ ≤ H t * Real.exp (-(1/2:ℝ)*lengthSq x)) :
    Differentiable ℂ (fun t => ∫ x, F x t) := by
  intro u
  obtain ⟨v,_,hv⟩ := (isCompact_closedBall u 2).exists_isMaxOn
    (nonempty_closedBall.mpr (by norm_num)) hh.continuousOn
  have hm : AEStronglyMeasurable (fun x => deriv (F x) u) volume :=
    ((stronglyMeasurable_deriv_with_param hf).comp_measurable
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hbd (x : Phase d) (t : ℂ) (ht : t ∈ ball u 1) :
      ‖deriv (F x) t‖ ≤ H v * Real.exp (-(1/2:ℝ)*lengthSq x) := by
    rw [←div_one (H v * _)]
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
      (hd x).diffContOnCl
    intro r hr
    apply (hb x r).trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply hv
    rw [mem_closedBall]
    linarith [mem_sphere.mp hr,mem_ball.mp ht,dist_triangle r t u]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => F x t) (F' := fun t x => deriv (F x) t)
    (ball_mem_nhds u zero_lt_one) (Eventually.of_forall fun t => (hi t).aestronglyMeasurable)
    (hi u) hm (Eventually.of_forall hbd)
    ((exp_length (d := d) (by norm_num : (0:ℝ)<1/2)).const_mul (H v))
    (Eventually.of_forall fun x t _ => (hd x t).hasDerivAt)).2.differentiableAt

#print axioms gauss_entire
end Flandrin.Graph
