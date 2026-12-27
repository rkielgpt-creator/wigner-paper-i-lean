module
public import WignerN
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
namespace Flandrin
open Complex MeasureTheory Filter
open scoped ComplexConjugate BigOperators
noncomputable section
theorem affine_scale {d:ℕ} (q:Fin d→ℝ) (r:ℝ) (F:(Fin d→ℝ)→ℝ) :
  (∫u:Fin d→ℝ, F (q+r•u))= |r|⁻¹^d * ∫x,F x := by
  rw [Measure.integral_comp_smul (volume:Measure (Fin d→ℝ)) (fun x=>F (q+x)) r,integral_add_left_eq_self]
  simp [Module.finrank_pi,abs_inv,abs_pow,inv_pow,smul_eq_mul]
theorem affine_square_L1 {d:ℕ} (q:Fin d→ℝ) (r:ℝ) (hr:r≠0) (F:(Fin d→ℝ)→ℝ) (hf:Integrable F) :
    Integrable (fun u:Fin d→ℝ=>F (q+r•u)) := by
  have h : Integrable (fun x=>F (q+x)) := ((measurePreserving_add_left (volume:Measure (Fin d→ℝ)) q).integrable_comp_emb (Homeomorph.addLeft q).isClosedEmbedding.measurableEmbedding).mpr hf
  exact (integrable_comp_smul_iff volume (fun x=>F (q+x)) hr).mpr h
/-- For every physical L² wavefunction the literal diagonal Wigner oscillatory
integral has the uniform phase-space bound. This permits actual finite-volume
cutoff forms, not an ad hoc extension of scalar Laguerre coefficients. -/
theorem wignerN_diagonal_bound {d:ℕ} (f:(Fin d→ℝ)→ℂ) (hf:MemLp f 2 volume)
    (q p:Fin d→ℝ) : ‖wignerN f f q p‖ ≤ (Real.pi⁻¹)^d * ∫ x, ‖f x‖^2 := by
  let W (x:Fin d→ℝ) := ‖f x‖^2
  let h : ℝ := 1/2
  have hi : Integrable W := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hp := affine_square_L1 q h (by norm_num [h]) W hi
  have hm := affine_square_L1 q (-h) (by norm_num [h]) W hi
  let H (u:Fin d→ℝ) := (W (q+h•u)+W (q+(-h)•u))/2
  have hH : Integrable H := (hp.add hm).div_const 2
  have hI : (∫u,H u)=(2:ℝ)^d*∫ x,W x := by
    unfold H
    rw [integral_div,integral_add hp hm,affine_scale,affine_scale]
    norm_num [h]
  let K (u:Fin d→ℝ) := Complex.exp (∑ i,-(I*(u i)*(p i))) *
    f (fun i=>q i+u i/2) * conj (f (fun i=>q i-u i/2))
  have hmod (u:Fin d→ℝ) : ‖K u‖≤H u := by
    have ht : ‖Complex.exp (∑ i,-(I*(u i)*(p i)))‖=1 := by simp [Complex.norm_exp,Complex.re_sum,Complex.mul_re]
    simp only [K,norm_mul,ht,one_mul,norm_conj]
    have hplus : (fun i=>q i+u i/2)=q+h•u := by ext i; change _=q i+h*u i; dsimp [h]; ring
    have hminus : (fun i=>q i-u i/2)=q+(-h)•u := by ext i; change _=q i+-h*u i; dsimp [h]; ring
    rw [hplus,hminus]; unfold H W
    nlinarith [sq_nonneg (‖f (q+h•u)‖-‖f (q+(-h)•u)‖)]
  have hK := (norm_integral_le_of_norm_le hH (Eventually.of_forall hmod)).trans_eq hI
  unfold wignerN
  change ‖(1/(2*(Real.pi:ℂ)))^d * (∫ u,K u)‖ ≤ _
  rw [norm_mul,norm_pow,norm_div,norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  norm_num only [Complex.norm_ofNat]
  calc
    _ ≤ (1/(2*Real.pi))^d * (2^d * ∫ x,W x) := mul_le_mul_of_nonneg_left hK (by positivity)
    _ = _ := by rw [←mul_assoc,←mul_pow]; congr 2; field_simp [Real.pi_ne_zero]
#print axioms wignerN_diagonal_bound
end
end Flandrin
