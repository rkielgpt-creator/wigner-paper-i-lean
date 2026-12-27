module
public import Reflect
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
namespace Flandrin
open MeasureTheory Complex Filter
open scoped ComplexConjugate ComplexInnerProductSpace BigOperators
noncomputable section
theorem phase_half {d:ℕ} (q p u:Xspace d) : packetPhase q p (q+(1/2:ℝ)•u)=
    Complex.exp (∑i,-(I*(u i)*(p i))) := by
  unfold packetPhase; congr 1; apply Finset.sum_congr rfl; intro i _
  change -(I*(2*(((q i+(1/2:ℝ)*u i:ℝ):ℂ)-q i))*(p i)) = _
  push_cast; ring
theorem reflect_half {d:ℕ} (q u:Xspace d) : reflectAt q (q+(1/2:ℝ)•u)=(fun i=>q i-u i/2) := by
  ext i; change 2*q i-(q i+(1/2:ℝ)*u i)=_; ring
theorem wigner_reflected_integral {d:ℕ} (f g:Xspace d→ℂ) (q p:Xspace d) :
    wignerN f g q p = ((Real.pi:ℂ)⁻¹)^d * ∫x:Xspace d,
      packetPhase q p x*f x*conj (g (reflectAt q x)) := by
  let F (x:Xspace d) := packetPhase q p x*f x*conj (g (reflectAt q x))
  have hf (u:Xspace d) : F (q+(1/2:ℝ)•u)=Complex.exp (∑i,-(I*(u i)*(p i)))*
      f (fun i=>q i+u i/2)*conj (g (fun i=>q i-u i/2)) := by
    unfold F; rw [phase_half,reflect_half]
    have h : q+(1/2:ℝ)•u=(fun i=>q i+u i/2) := by ext i; change q i+(1/2:ℝ)*u i=_; ring
    rw [h]
  unfold wignerN
  change (1/(2*(Real.pi:ℂ)))^d * (∫u:Xspace d,_)=_
  simp_rw [←hf]
  rw [Measure.integral_comp_smul (volume:Measure (Xspace d)) (fun x=>F (q+x)) (1/2:ℝ),
    integral_add_left_eq_self]
  simp only [Module.finrank_pi,abs_inv,abs_pow,abs_of_pos (by norm_num : 0<(1/2:ℝ)),←inv_pow]
  norm_num only [inv_div,div_one]
  rw [Algebra.smul_def,Fintype.card_fin,map_pow]
  norm_num only [map_ofNat]
  rw [←mul_assoc,←mul_pow]
  congr 2; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
/-- A genuine Wigner integral evaluated on arbitrary representatives of
physical L² vectors, with an exact bounded evaluation on the Hilbert space.
Reflection and translation preserve null sets, so no pointwise representative
ambiguity is hidden in the oscillatory kernel. -/
theorem wigner_hilbert {d:ℕ} (f g:Xspace d→ℂ) (F G:PhysicalH d) (hf:F=ᵐ[volume]f)
    (hg:G=ᵐ[volume]g) (q p:Xspace d) :
    wignerN f g q p=((Real.pi:ℂ)⁻¹)^d*⟪phaseReflect q p G,F⟫ := by
  rw [wigner_reflected_integral,MeasureTheory.L2.inner_def]
  congr 1; apply integral_congr_ae
  filter_upwards [hf,phaseReflect_ae q p G,(reflect_preserving q).quasiMeasurePreserving.ae hg] with x h1 h2 h3
  simp only [RCLike.inner_apply,h1,h2,h3,map_mul,conj_conj]; ring
theorem wigner_cross_bound {d:ℕ} (F G:PhysicalH d) (q p:Xspace d) :
    ‖wignerN F G q p‖≤Real.pi⁻¹^d*(‖G‖*‖F‖) := by
  rw [wigner_hilbert F G F G EventuallyEq.rfl EventuallyEq.rfl,norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa using norm_inner_le_norm (phaseReflect q p G) F
#print axioms wigner_hilbert
#print axioms wigner_cross_bound
end
end Flandrin
