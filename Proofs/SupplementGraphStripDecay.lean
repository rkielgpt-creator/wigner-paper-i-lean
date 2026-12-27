module
public import SupplementGraphStripLift

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open Set
open scoped Matrix Matrix.Norms.Operator ContDiff
variable {P Q : Mat d} {u : ℝ × ℝ} {y : ℝ}

theorem axis_secant {r : ℝ} (hr : 0 < r) (x : ℝ) :
    1 + |x| ≤ (1+r) * Real.sqrt (1 + (r⁻¹*x)^2) := by
  have h1 : 1 ≤ Real.sqrt (1 + (r⁻¹*x)^2) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]
    nlinarith [sq_nonneg (r⁻¹*x)]
  have h2 : |r⁻¹*x| ≤ Real.sqrt (1 + (r⁻¹*x)^2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [abs_mul,abs_inv,abs_of_pos hr] at h2
  rw [add_mul,one_mul]
  apply add_le_add h1
  exact (inv_mul_le_iff₀ hr).mp h2

theorem factor_decay (hp : P.PosDef) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < factor (x • P) ∧
      (factor (x • P))⁻¹ ≤ C / (1+|x|)^d := by
  obtain ⟨f⟩ := frame_exists hp
  let C := ∏ i, (1+f.data.r i)
  refine ⟨C,Finset.prod_pos (fun i _ => add_pos zero_lt_one (f.data.pos i)),?_⟩
  intro x
  have hf : factor (x • P) = f.factor x := by
    rw [factor,f.det_eq,abs_of_nonneg (sq_nonneg _),Real.sqrt_sq (f.factor_pos _).le]
  rw [hf]
  refine ⟨f.factor_pos _,?_⟩
  rw [←one_div,div_le_div_iff₀ (f.factor_pos _) (by positivity),one_mul]
  unfold C Frame.factor
  rw [← Finset.prod_mul_distrib,show (1+|x|)^d = ∏ _i : Fin d, (1+|x|) by simp]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
    (fun i _ => axis_secant (f.data.pos i) _)

#print axioms factor_decay
end Flandrin.Graph
