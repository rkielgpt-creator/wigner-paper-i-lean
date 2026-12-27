module
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open Complex Filter
open scoped ENNReal BigOperators
noncomputable section
abbrev CoeffH (ι:Type*) := lp (fun _:ι=>ℂ) 2
theorem diag_coord {ι:Type*} (m:ι→ℝ) (C:ℝ) (hC:0≤C) (hb:∀i,|m i|≤C) (x:CoeffH ι) (i:ι) :
    ‖(m i:ℂ)*x i‖ ≤ ‖((C:ℂ)•x:CoeffH ι) i‖ := by
  change ‖(m i:ℂ)*x i‖ ≤ ‖(C:ℂ)*x i‖
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _)
def diagLinear {ι:Type*} (m:ι→ℝ) (C:ℝ) (hC:0≤C) (hb:∀i,|m i|≤C) : CoeffH ι →ₗ[ℂ] CoeffH ι where
  toFun x := ⟨fun i=>(m i:ℂ)*x i, (((C:ℂ)•x:CoeffH ι).memℓp).mono' (diag_coord m C hC hb x)⟩
  map_add' x y := by ext i; change (m i:ℂ)*(x i+y i)=_; exact mul_add _ _ _
  map_smul' a x := by ext i; change (m i:ℂ)*(a*x i)=a*((m i:ℂ)*x i); ring
theorem diag_norm_bound {ι:Type*} (m:ι→ℝ) (C:ℝ) (hC:0≤C) (hb:∀i,|m i|≤C) (x:CoeffH ι) :
    ‖diagLinear m C hC hb x‖ ≤ C*‖x‖ := by
  have he : ‖((C:ℂ)•x:CoeffH ι)‖=C*‖x‖ := by rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC]
  rw [←he]
  apply lp.norm_mono (by norm_num)
  exact diag_coord m C hC hb x
def diagOperator {ι:Type*} (m:ι→ℝ) (C:ℝ) (hC:0≤C) (hb:∀i,|m i|≤C) : CoeffH ι →L[ℂ] CoeffH ι :=
  (diagLinear m C hC hb).mkContinuous C (diag_norm_bound m C hC hb)
theorem diag_operator_bound {ι:Type*} (m:ι→ℝ) (C:ℝ) (hC:0≤C) (hb:∀i,|m i|≤C) :
    ‖diagOperator m C hC hb‖≤C := (diagOperator m C hC hb).opNorm_le_bound hC (diag_norm_bound m C hC hb)
theorem l2_coord_square {ι:Type*} (x:CoeffH ι) : ‖x‖^2=∑' i,‖x i‖^2 := by
  simpa using lp.norm_rpow_eq_tsum (p:=(2:ℝ≥0∞)) (by norm_num) x
theorem l2_sq_summable {ι:Type*} (x:CoeffH ι) : Summable (fun i=>‖x i‖^2) := by
  simpa using x.memℓp.summable (show 0<(2:ℝ≥0∞).toReal by norm_num)
/-- If one occupied coordinate lies strictly below the extremal absolute
multiplier, then attainment of the operator norm on the input is impossible.
No uniform spectral gap over the infinitely many nonvacuum coordinates is needed. -/
theorem diag_norm_strict {ι:Type*} (m:ι→ℝ) (C:ℝ) (hC:0≤C) (hb:∀i,|m i|≤C) (x:CoeffH ι)
    (j:ι) (hj:|m j|<C) (hx:x j≠0) : ‖diagOperator m C hC hb x‖ < C*‖x‖ := by
  let y:=diagOperator m C hC hb x
  let z:CoeffH ι := (C:ℂ)•x
  have hle (i:ι) : ‖y i‖≤‖z i‖ := diag_coord m C hC hb x i
  have hlt : ‖y j‖<‖z j‖ := by
    change ‖(m j:ℂ)*x j‖ < ‖(C:ℂ)*x j‖
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC]
    exact mul_lt_mul_of_pos_right hj (norm_pos_iff.mpr hx)
  have H := Summable.tsum_lt_tsum (fun i=>sq_le_sq' (by linarith [norm_nonneg (y i),norm_nonneg (z i)]) (hle i))
    (i:=j) (sq_lt_sq' (by linarith [norm_nonneg (y j),norm_nonneg (z j)]) hlt)
    (l2_sq_summable y) (l2_sq_summable z)
  rw [←l2_coord_square y,←l2_coord_square z] at H
  have : ‖y‖<‖z‖ := by nlinarith [norm_nonneg y,norm_nonneg z]
  simpa only [z,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC] using this
#print axioms diag_operator_bound
#print axioms diag_norm_strict
end
end Flandrin
