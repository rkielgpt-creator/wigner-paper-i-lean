module
public import SupplementGraphStripAnalytic

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix Matrix.Norms.Operator ContDiff
variable {P Q : Mat d} {u : ℝ × ℝ} {y : ℝ}

def stripAmplitude (P Q : Mat d) (u : ℝ × ℝ) (y : ℝ) :=
  Real.sqrt |(denominator P Q u 0).det / (denominator P Q u y).det|

theorem stripAmplitude_smooth (hp : P.PosDef) (hu : u ≠ 0)
    (hi : IsUnit (denominator P Q u y).det) :
    ContDiffAt ℝ ∞ (Function.uncurry (stripAmplitude P Q)) (u,y) := by
  have ha : AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ => z.1.1) (u,y) :=
    analyticAt_fst.comp analyticAt_fst
  have hb : AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ => z.1.2) (u,y) :=
    analyticAt_snd.comp analyticAt_fst
  have hD := analytic_det_matrix (analytic_denominator P Q ha hb analyticAt_snd)
  have h₀ := analytic_det_matrix (analytic_denominator P Q ha hb (analyticAt_const (v := 0)))
  have ht : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ =>
      (denominator P Q p.1 0).det / (denominator P Q p.1 p.2).det) (u,y) :=
    (h₀.div hD hi.ne_zero).contDiffAt
  have hn := div_ne_zero (denominator_axis hp Q hu).ne_zero hi.ne_zero
  exact (ht.norm ℝ hn).sqrt (norm_ne_zero_iff.mpr hn)

theorem stripAmplitude_zero (hp : P.PosDef) (Q : Mat d) (hu : u ≠ 0) :
    stripAmplitude P Q u 0 = 1 := by
  rw [stripAmplitude,div_self (denominator_axis hp Q hu).ne_zero,abs_one,Real.sqrt_one]

theorem stripAmplitude_formula (hp : P.IsSymm) (hq : Q.IsSymm)
    (ha : u.1 ≠ 0) (y : ℝ) :
    stripAmplitude P Q u y = factor ((u.2/u.1) • P) / factor (mix P Q (u.2/u.1) y) := by
  rw [stripAmplitude,denominator_rescale _ _ ha,denominator_rescale _ _ ha,
    mul_div_mul_left _ _ (pow_ne_zero _ ha),cayley_det_sign (mix_symm hp hq _ _),
    cayley_det_sign (mix_symm hp hq _ _),abs_div,Real.sqrt_div (abs_nonneg _),
    show mix P Q (u.2/u.1) 0 = (u.2/u.1) • P by simp [mix]]
  rfl

#print axioms stripAmplitude_smooth
end Flandrin.Graph
