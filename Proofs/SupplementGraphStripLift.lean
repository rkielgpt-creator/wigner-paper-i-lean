module
public import SupplementGraphStripWindow

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open Set
open scoped Matrix Matrix.Norms.Operator ContDiff
variable {P Q : Mat d} {u : ℝ × ℝ} {y : ℝ}

def axisParameter (x : ℝ) := ‖((1:ℝ),x)‖⁻¹ • ((1:ℝ),x)

theorem axis_param (x : ℝ) :
    axisParameter x ∈ sphere (0:ℝ × ℝ) 1 ∧ (axisParameter x).1 ≠ 0 ∧
    (axisParameter x).2 / (axisParameter x).1 = x := by
  have hn : 0 < ‖((1:ℝ),x)‖ := norm_pos_iff.mpr (by simp)
  constructor
  · rw [mem_sphere,dist_zero_right,axisParameter,norm_smul,Real.norm_of_nonneg
      (by positivity),inv_mul_cancel₀ hn.ne']
  simp only [axisParameter,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_one]
  exact ⟨inv_ne_zero hn.ne',by rw [div_eq_iff (inv_ne_zero hn.ne'),mul_comm]⟩

theorem strip_factor (hd : 0 < d) (hp : P.PosDef) (hq : Q.IsSymm) (hu : u ≠ 0)
    (ha : u.1 ≠ 0) (h : ∀ t ∈ uIcc (0:ℝ) y, IsUnit (denominator P Q u t).det ∧
      IsUnit (stripCurve P Q u t + 1).det) :
    physical (mix P Q (u.2/u.1) y) =
      (chartLift (stripCurve P Q u y)).trans (physical ((u.2/u.1) • P)) := by
  have hs : P.IsSymm := by simpa [Matrix.IsSymm] using hp.isHermitian.eq
  rw [stripCurve_eq hp hu ha (h _ right_mem_uIcc).1]
  apply axis_factor hd hs hq (fun t ht => (denominator_good ha).mp (h t ht).1)
  intro t ht
  rw [←stripCurve_eq hp hu ha (h t ht).1]
  exact (h t ht).2

theorem strip_lift (hd : 0 < d) (hp : P.PosDef) (hq : Q.IsSymm)
    {V : Set (Mat d)} (hV : V ∈ 𝓝 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ u ∈ sphere (0:ℝ × ℝ) 1, ∀ y : ℝ, |y| ≤ r →
      stripCurve P Q u y ∈ V ∧ stripCurve P Q u y ∈ Matrix.symplecticGroup (Fin d) ℝ ∧
      AnalyticAt ℝ (Function.uncurry (stripCurve P Q)) (u,y) ∧
      ContDiffAt ℝ ∞ (Function.uncurry (stripAmplitude P Q)) (u,y) ∧
      (u.1 ≠ 0 → good P Q y (u.2/u.1) ∧ physical (mix P Q (u.2/u.1) y) =
        (chartLift (stripCurve P Q u y)).trans (physical ((u.2/u.1) • P))) := by
  obtain ⟨r,hr,hw⟩ := strip_window hp Q hV
  refine ⟨r,hr,?_⟩
  intro u hu y hy
  obtain ⟨hi,_,hv⟩ := hw u hu y hy
  have hn := sphere_ne_zero hu
  refine ⟨hv,stripCurve_symplectic hp hq hn hi,stripCurve_analytic hp hn hi,
    stripAmplitude_smooth hp hn hi,fun ha => ⟨(denominator_good ha).mp hi,
    strip_factor hd hp hq hn ha ?_⟩⟩
  intro t ht
  have ht' : |t| ≤ r := by
    rw [abs_le] at hy ⊢
    rcases mem_uIcc.mp ht with h|h <;> constructor <;> linarith
  exact ⟨(hw _ hu t ht').1,(hw _ hu t ht').2.1⟩

#print axioms strip_lift
end Flandrin.Graph
