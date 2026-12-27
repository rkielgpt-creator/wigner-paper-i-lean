module
public import SqueezeChirp
public import SqueezeWigner

@[expose] public section
namespace Flandrin
open MeasureTheory Complex
noncomputable section
theorem sqChirp_norm (A B C q p:ℝ) :
 ‖sqChirp A B C q p‖ = Real.exp (-A*q^2)*Real.exp (-B*p^2) := by
  rw [←Real.exp_add];unfold sqChirp;rw [Complex.norm_exp];congr 1
  rw [show -(A:ℂ)*(q:ℂ)^2-(B:ℂ)*(p:ℂ)^2+I*C*q*p = ((-A*q^2+-B*p^2:ℝ):ℂ)+((C*q*p:ℝ):ℂ)*I by push_cast;ring]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]
theorem sqChirp_int (A B C:ℝ) (hA:0<A) (hB:0<B) :
 Integrable (fun z:ℝ×ℝ=>sqChirp A B C z.1 z.2) (volume.prod volume) := by
  apply ((integrable_exp_neg_mul_sq hA).mul_prod (integrable_exp_neg_mul_sq hB)).mono'
  · unfold sqChirp;fun_prop
  · filter_upwards with z;simp [sqChirp_norm]
theorem squeeze_phase_ident (a c q p:ℝ) (ha:0<a) (hc:0<c) :
 Complex.exp (squeezePhase a c q p) = sqChirp (2*a*c/(a+c)) (2/(a+c)) (2*(a-c)/(a+c)) q p := by
  unfold sqChirp squeezePhase;congr 1;push_cast
  have h:(a:ℂ)+c≠0:=by exact_mod_cast (show a+c≠0 by positivity)
  field_simp [h];ring
theorem squeeze_wigner_int (k l a c:ℝ) (ha:0<a) (hc:0<c) :
 Integrable (fun z:ℝ×ℝ=>wigner1 (squeezeG k a) (squeezeG l c) z.1 z.2) (volume.prod volume) := by
  simp_rw [squeeze_wigner _ _ _ _ _ _ ha hc,squeeze_phase_ident _ _ _ _ ha hc]
  exact (sqChirp_int _ _ _ (by positivity) (by positivity)).const_mul _
#print axioms squeeze_wigner_int
end
end Flandrin