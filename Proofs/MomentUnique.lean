module
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open MeasureTheory Set Filter
open scoped Polynomial Topology
noncomputable section
/-- Uniqueness engine for a finite signed radial functional: vanishing of all
monomial moments yields vanishing against every continuous test on [0,1].
No measure convergence or unsigned inequality is assumed. -/
theorem compact_moment_tests {Ω:Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → Icc (0:ℝ) 1) (hX : Measurable X) (h : Ω → ℝ) (hh : Integrable h μ)
    (hm : ∀ n:ℕ, (∫ x,(X x:ℝ)^n*h x ∂μ)=0)
    (g : C(Icc (0:ℝ) 1,ℝ)) : (∫ x,g (X x)*h x ∂μ)=0 := by
  let Φ (f : C(Icc (0:ℝ) 1,ℝ)) := ∫ x,f (X x)* h x ∂μ
  have hI (f : C(Icc (0:ℝ) 1,ℝ)) : Integrable (fun x => f (X x)*h x) μ := by
    apply (hh.norm.const_mul ‖f‖).mono'
      ((f.continuous.measurable.comp hX).aestronglyMeasurable.mul hh.aestronglyMeasurable)
    exact Eventually.of_forall (fun x => by change ‖f (X x)*h x‖ ≤ _; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _))
  have hP (p : ℝ[X]) : (∫ x,p.eval (X x:ℝ)*h x ∂μ)=0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp_rw [Polynomial.eval_add,add_mul]
      have hIp : Integrable (fun x => p.eval (X x:ℝ)*h x) μ := hI (p.toContinuousMapOn _)
      have hIq : Integrable (fun x => q.eval (X x:ℝ)*h x) μ := hI (q.toContinuousMapOn _)
      rw [integral_add hIp hIq,hp,hq,add_zero]
    | monomial n r =>
      simp only [Polynomial.eval_monomial,mul_assoc,integral_const_mul,hm,mul_zero]
  have hL (f g : C(Icc (0:ℝ) 1,ℝ)) : ‖Φ f-Φ g‖ ≤ ‖f-g‖ * ∫ x,‖h x‖ ∂μ := by
    unfold Φ
    rw [←integral_sub (hI f) (hI g),← integral_const_mul]
    apply norm_integral_le_of_norm_le (hh.norm.const_mul _)
    apply Eventually.of_forall; intro x
    rw [←sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right ((f-g).norm_coe_le_norm _) (norm_nonneg _)
  have hcont : Continuous Φ := by
    apply LipschitzWith.continuous (K:=⟨∫ x,‖h x‖ ∂μ,integral_nonneg (fun _ => norm_nonneg _)⟩)
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [dist_eq_norm,dist_eq_norm]
    change ‖Φ f-Φ g‖ ≤ (∫ x,‖h x‖ ∂μ)*‖f-g‖
    rw [mul_comm]; exact hL f g
  have hc : IsClosed {f | Φ f=0} := isClosed_eq hcont continuous_const
  have hsub : (polynomialFunctions (Icc (0:ℝ) 1) : Set C(Icc (0:ℝ) 1,ℝ)) ⊆ {f | Φ f=0} := by
    rw [polynomialFunctions_coe]
    rintro f ⟨p,rfl⟩
    exact hP p
  exact (closure_minimal hsub hc) (continuousMap_mem_polynomialFunctions_closure 0 1 g)
#print axioms compact_moment_tests
end
end Flandrin
