module
public import SupplementGraphStreetArray

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV Set InverseCutoff
open scoped Topology Matrix.Norms.Operator Real

variable {d : ℕ}

open WignerPaperISteinStreet

theorem symmetric_rational (e x y : ℝ) :
    symmetric e x y =
      (den y)⁻¹ • (halfNumerator e y * cx e x * halfNumerator e y) := by
  rw [symmetric,half_eq,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ←sq,h0_sq]

theorem den_analytic {p : ℝ × ℝ} {f : ℝ × ℝ → ℝ} (hf : AnalyticAt ℝ f p) :
    AnalyticAt ℝ (fun z => den (f z)) p := analyticAt_const.add (hf.pow 2)

theorem symmetric_analytic (e : ℝ) (p : ℝ × ℝ) :
    AnalyticAt ℝ (Function.uncurry (symmetric e)) p := by
  have hx : AnalyticAt ℝ (fun z : ℝ × ℝ => z.1) p := analyticAt_fst
  have hy : AnalyticAt ℝ (fun z : ℝ × ℝ => z.2) p := analyticAt_snd
  have hh : AnalyticAt ℝ (fun z : ℝ × ℝ => halfNumerator e z.2) p :=
    analyticAt_const.add (hy.smul analyticAt_const)
  have hu : AnalyticAt ℝ (fun z : ℝ × ℝ => u z.1) p :=
    (analyticAt_const.sub (hx.pow 2)).div (den_analytic hx) (den_pos _).ne'
  have hv : AnalyticAt ℝ (fun z : ℝ × ℝ => v z.1) p :=
    (analyticAt_const.mul hx).div (den_analytic hx) (den_pos _).ne'
  have hc : AnalyticAt ℝ (fun z : ℝ × ℝ => cx e z.1) p :=
    (hu.smul analyticAt_const).add (hv.smul analyticAt_const)
  change AnalyticAt ℝ (fun z : ℝ × ℝ => symmetric e z.1 z.2) p
  simp_rw [symmetric_rational]
  exact ((den_analytic hy).inv (den_pos _).ne').smul ((hh.mul hc).mul hh)

theorem mixed_analytic (e : ℝ) (p : ℝ × ℝ) :
    AnalyticAt ℝ (fun z : ℝ × ℝ => mixed11 e (-z.1) (-z.2)) p ∧
    AnalyticAt ℝ (fun z : ℝ × ℝ => mixed12 e (-z.1) (-z.2)) p ∧
    AnalyticAt ℝ (fun z : ℝ × ℝ => mixed21 (-z.1) (-z.2)) p := by
  have hx : AnalyticAt ℝ (fun z : ℝ × ℝ => -z.1) p := analyticAt_fst.neg
  have hy : AnalyticAt ℝ (fun z : ℝ × ℝ => -z.2) p := analyticAt_snd.neg
  have ha : AnalyticAt ℝ (fun z : ℝ × ℝ => a0 (-z.1)) p :=
    analyticAt_const.div (den_analytic hx) (den_pos _).ne'
  have hb : AnalyticAt ℝ (fun z : ℝ × ℝ => b0 (-z.2)) p :=
    analyticAt_const.div (den_analytic hy) (den_pos _).ne'
  have hu : AnalyticAt ℝ (fun z : ℝ × ℝ => u (-z.1)) p :=
    (analyticAt_const.sub (hx.pow 2)).div (den_analytic hx) (den_pos _).ne'
  have hv : AnalyticAt ℝ (fun z : ℝ × ℝ => u (-z.2)) p :=
    (analyticAt_const.sub (hy.pow 2)).div (den_analytic hy) (den_pos _).ne'
  have ht := ((((analyticAt_const (v := 2*c e)).mul hx).mul hy).mul (hb.pow 2)).mul (ha.pow 2)
  have hw := ((((analyticAt_const (v := 4*c e)).mul hx).mul hy).mul (hb.pow 2)).mul (ha.pow 2)
  exact ⟨((ha.neg.mul hb).add (((hb.mul hu).mul ha).mul hv)).add ht,
    (((analyticAt_const.mul ha).mul hb).add
      (((analyticAt_const.mul (hb.pow 2)).mul hu).mul ha)).add hw,
    (analyticAt_const.mul hb).mul (ha.pow 2)⟩

#print axioms mixed_analytic
#print axioms symmetric_analytic
end Flandrin.Graph
