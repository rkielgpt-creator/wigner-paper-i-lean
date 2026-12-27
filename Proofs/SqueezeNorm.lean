module
public import SqueezeWigner
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
namespace Flandrin
open MeasureTheory Complex Real Filter
noncomputable section
theorem squeezeG_sq_norm_int (k a:ℝ) (ha:0<a) :
  Integrable (fun x:ℝ=>‖squeezeG k a x‖^2) ∧
    (∫x:ℝ,‖squeezeG k a x‖^2)=k^2*Real.sqrt (Real.pi/a) := by
  have hx (x:ℝ) : ‖squeezeG k a x‖^2=k^2*Real.exp (-a*x^2) := by
    simp only [squeezeG,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow]
    rw [sq (Real.exp _),←Real.exp_add];congr 2;ring
  simp_rw [hx]
  constructor
  · exact (integrable_exp_neg_mul_sq ha).const_mul _
  · rw [integral_const_mul,integral_gaussian]
theorem squeeze_sum_norm (r:ℝ) (hr:0<r) :
   (∫x:ℝ,‖squeezeG r (r^4) x+squeezeG r⁻¹ (r⁻¹^4) x‖^2) ≤ 4*Real.sqrt Real.pi := by
  have hi (a:ℝ) (ha:0<a) := squeezeG_sq_norm_int a (a^4) (by positivity)
  have hv (a:ℝ) (ha:0<a) : a^2*Real.sqrt (Real.pi/a^4)=Real.sqrt Real.pi := by
    rw [Real.sqrt_div Real.pi_pos.le,show a^4=(a^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
    field_simp
  have htop : Integrable (fun x:ℝ=>2*(‖squeezeG r (r^4) x‖^2+‖squeezeG r⁻¹ (r⁻¹^4) x‖^2)) :=
    ((hi r hr).1.add (hi r⁻¹ (inv_pos.mpr hr)).1).const_mul _
  have hbound (x:ℝ) : ‖squeezeG r (r^4) x+squeezeG r⁻¹ (r⁻¹^4) x‖^2≤2*(‖squeezeG r (r^4) x‖^2+‖squeezeG r⁻¹ (r⁻¹^4) x‖^2) := by
    have h:=sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr (norm_add_le (squeezeG r (r^4) x) (squeezeG r⁻¹ (r⁻¹^4) x))
    linarith [sq_nonneg (‖squeezeG r (r^4) x‖-‖squeezeG r⁻¹ (r⁻¹^4) x‖)]
  calc
    _ ≤ ∫x:ℝ,2*(‖squeezeG r (r^4) x‖^2+‖squeezeG r⁻¹ (r⁻¹^4) x‖^2) := by
      apply integral_mono_of_nonneg (by filter_upwards with x;positivity) htop
      exact ae_of_all _ hbound
    _ = _ := by rw [integral_const_mul,integral_add (hi r hr).1 (hi r⁻¹ (inv_pos.mpr hr)).1,(hi r hr).2,(hi r⁻¹ (inv_pos.mpr hr)).2,hv r hr,hv r⁻¹ (inv_pos.mpr hr)];ring
#print axioms squeeze_sum_norm
end
end Flandrin