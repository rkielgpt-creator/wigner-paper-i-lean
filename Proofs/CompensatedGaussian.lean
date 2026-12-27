module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open Real
noncomputable section
/-- Global compensated Gaussian-polynomial envelope, after complexifying a
unit real phase-space direction within a disk of radius δ. At ρ=sqrt(k/2)
the monomial degree k exactly matches the damping. -/
theorem compensated_line_log {ρ r δ:ℝ} (hρ:0<ρ) (hr:0≤r) (hδ:0≤δ) (hu:0<r+δ):
 ρ^2-r^2+2*r*δ+δ^2+2*ρ^2*Real.log ((r+δ)/ρ) ≤ 4*ρ*δ+4*δ^2 := by
  have h:=Real.log_le_sub_one_of_pos (div_pos hu hρ)
  have h':2*ρ^2*Real.log ((r+δ)/ρ)≤2*ρ*(r+δ-ρ) := by
    have H:=mul_le_mul_of_nonneg_left h (by positivity :0≤2*ρ^2)
    convert H using 1
    field_simp
  nlinarith [sq_nonneg ((r+δ)-ρ-2*δ),sq_nonneg δ]
theorem compensated_line_bound {k:ℕ} {ρ r δ:ℝ} (hρ:0<ρ) (hk:(k:ℝ)=2*ρ^2)
 (hr:0≤r) (hδ:0<δ):
 Real.exp (ρ^2-r^2+2*r*δ+δ^2)*((r+δ)/ρ)^k≤Real.exp (4*ρ*δ+4*δ^2) := by
  have hu:0<r+δ:=by linarith
  have H:=Real.exp_le_exp.mpr (compensated_line_log hρ hr hδ.le hu)
  rw [←hk,Real.exp_add,Real.exp_natCast_mul,Real.exp_log (div_pos hu hρ)] at H
  exact H
/-- Uniform absolute constant when δ≤1/ρ. -/
theorem compensated_line_constant {k:ℕ} {ρ r δ:ℝ} (hρ:1≤ρ) (hk:(k:ℝ)=2*ρ^2)
 (hr:0≤r) (hδ:0<δ) (hw:δ≤ρ⁻¹):
 Real.exp (ρ^2-r^2+2*r*δ+δ^2)*((r+δ)/ρ)^k≤Real.exp 8 := by
  have hρ':0<ρ:=by linarith
  have h1:=mul_le_mul_of_nonneg_left hw hρ'.le
  rw [mul_inv_cancel₀ hρ'.ne'] at h1
  have d1:δ≤1:=hw.trans (inv_le_one_of_one_le₀ hρ)
  exact (compensated_line_bound hρ' hk hr hδ).trans (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr d1)]))
#print axioms compensated_line_constant
end
end Flandrin