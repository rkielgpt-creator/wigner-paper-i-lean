module
public import SupplementGraphStripMatrix

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix Matrix.Norms.Operator ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {P Q : Mat d} {a b c : E → ℝ} {u : ℝ × ℝ} {y : ℝ}

theorem analytic_inv_matrix {F : E → Mat d} (h : AnalyticAt ℝ F x)
    (hu : IsUnit (F x).det) : AnalyticAt ℝ (fun z => (F z)⁻¹) x := by
  have hi : AnalyticAt ℝ Ring.inverse (F x) := by
    obtain ⟨V,hV⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hu
    rw [← hV]
    exact analyticAt_inverse V
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact hi.comp h

theorem analytic_det_matrix {F : E → Mat d} (h : AnalyticAt ℝ F x) :
    AnalyticAt ℝ (fun z => (F z).det) x := by
  simp_rw [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.mul analyticAt_const
  apply Finset.analyticAt_fun_prod
  intro i _
  exact ((Matrix.entryLinearMap ℝ ℝ (σ i) i).toContinuousLinearMap.analyticAt _).comp h

theorem analytic_pencil (P Q : Mat d) (ha : AnalyticAt ℝ a x)
    (hb : AnalyticAt ℝ b x) (hc : AnalyticAt ℝ c x) :
    AnalyticAt ℝ (fun z => pencil P Q (a z,b z) (c z)) x :=
  analyticAt_const.mul ((hb.smul analyticAt_const).add ((ha.mul hc).smul analyticAt_const))

theorem analytic_denominator (P Q : Mat d) (ha : AnalyticAt ℝ a x)
    (hb : AnalyticAt ℝ b x) (hc : AnalyticAt ℝ c x) :
    AnalyticAt ℝ (fun z => denominator P Q (a z,b z) (c z)) x :=
  (ha.smul analyticAt_const).sub (analytic_pencil P Q ha hb hc)

theorem analytic_stripMatrix (ha : AnalyticAt ℝ a x)
    (hb : AnalyticAt ℝ b x) (hc : AnalyticAt ℝ c x)
    (hi : IsUnit (denominator P Q (a x,b x) (c x)).det) :
    AnalyticAt ℝ (fun z => stripMatrix P Q (a z,b z) (c z)) x :=
  (analytic_inv_matrix (analytic_denominator P Q ha hb hc) hi).mul
    ((ha.smul analyticAt_const).add (analytic_pencil P Q ha hb hc))

theorem stripCurve_analytic (hp : P.PosDef) (hu : u ≠ 0)
    (hi : IsUnit (denominator P Q u y).det) :
    AnalyticAt ℝ (Function.uncurry (stripCurve P Q)) (u,y) := by
  have ha : AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ => z.1.1) (u,y) :=
    analyticAt_fst.comp analyticAt_fst
  have hb : AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ => z.1.2) (u,y) :=
    analyticAt_snd.comp analyticAt_fst
  exact (analytic_inv_matrix (analytic_stripMatrix ha hb analyticAt_const
    (denominator_axis hp Q hu)) (strip_axis_invertible hp Q hu)).mul
    (analytic_stripMatrix ha hb analyticAt_snd hi)

#print axioms stripCurve_analytic
end Flandrin.Graph
