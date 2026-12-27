module
public import SupplementGraphBody
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix Matrix.Norms.Operator
variable {P Q : Mat d} {x y : ℝ}

def good (P Q : Mat d) (y x : ℝ) := IsUnit (1-paperJ d * mix P Q x y).det

theorem mix_symm (hp : P.IsSymm) (hq : Q.IsSymm) (x y : ℝ) : (mix P Q x y).IsSymm :=
  (hp.smul _).add (hq.smul _)

theorem good_near (h : good P Q y x) : ∀ᶠ t in 𝓝 x, good P Q y t := by
  have hc : Continuous (fun t => (1-paperJ d * mix P Q t y).det) := by
    apply Continuous.matrix_det
    unfold mix
    fun_prop
  exact (hc.continuousAt.eventually_ne h.ne_zero).mono fun _ he => isUnit_iff_ne_zero.mpr he

def amplitude (P Q : Mat d) (y x : ℝ) := factor (mix P Q x y)

theorem amplitude_diff (hp : P.IsSymm) (hq : Q.IsSymm) (h : good P Q y x) :
    ContDiffAt ℝ 1 (amplitude P Q y) x := by
  have hd : ContDiff ℝ 1 (fun t => (1+paperJ d * mix P Q t y).det) := by
    simp only [Matrix.det_apply',Matrix.add_apply,mix,Matrix.mul_apply,Matrix.smul_apply,
      smul_eq_mul]
    fun_prop
  have hn : (1+paperJ d * mix P Q x y).det ≠ 0 := by
    rw [←cayley_det_sign (mix_symm hp hq _ _)]
    exact h.ne_zero
  exact (hd.contDiffAt.norm ℝ hn).sqrt (norm_ne_zero_iff.mpr hn)

theorem body_cont (h : good P Q y x) :
    ContinuousAt (fun t => body P (mix P Q t y)) x := by
  have hc : Continuous (fun t => 1-paperJ d * mix P Q t y) := by
    unfold mix; fun_prop
  have hh : ContinuousAt (fun t => (1-paperJ d * mix P Q t y)⁻¹) x := by
    apply (continuousAt_matrix_inv _ _).comp hc.continuousAt
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact
      (continuousAt_inv₀ (G₀ := ℝ) (show (1-paperJ d * mix P Q x y).det ≠ 0 from h.ne_zero))
  have ht : Continuous (fun A : Mat d => Aᵀ) := continuous_id.matrix_transpose
  exact (((ht.continuousAt.comp hh).neg.mul continuousAt_const).mul hh)

def correction (P Q : Mat d) (y x : ℝ) :=
  deriv (amplitude P Q y) x / amplitude P Q y x + drift P (mix P Q x y)


theorem contract_cont (d : ℕ) :
    Continuous (fun p : Mat d × Mat d => contract p.1 p.2 / 2) := by
  simp only [contract,LinearMap.coe_mk,AddHom.coe_mk]
  fun_prop

theorem rotate_cont (d : ℕ) : Continuous (fun A : Mat d => rotate A) := by
  unfold rotate
  fun_prop

theorem drift_cont (h : good P Q y x) :
    ContinuousAt (fun t => drift P (mix P Q t y)) x := by
  have hs : Continuous (fun t => mix P Q t y) := by unfold mix; fun_prop
  have hh := (rotate_cont d).continuousAt.comp (body_cont h)
  have hc := (hs.continuousAt.prodMk hh)
  have he := (contract_cont d).continuousAt.comp hc
  exact he

theorem correction_cont (hp : P.IsSymm) (hq : Q.IsSymm) (h : good P Q y x) :
    ContinuousAt (correction P Q y) x := by
  have ha := amplitude_diff hp hq h
  have hd : ContinuousAt (deriv (amplitude P Q y)) x :=
    (ha.continuousAt_fderiv (by decide)).clm_apply (continuousAt_const (y := (1:ℝ)))
  have hn : amplitude P Q y x ≠ 0 := (factor_pos (mix_symm hp hq _ _) h).ne'
  exact (hd.div ha.continuousAt hn).add (drift_cont h)

#print axioms correction_cont
end Flandrin.Graph
