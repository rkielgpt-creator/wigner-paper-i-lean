module
public import Forms

@[expose] public section
namespace Flandrin
open MeasureTheory Complex Set
open scoped ComplexConjugate ComplexInnerProductSpace
noncomputable section
theorem real_scale_mass {d:ℕ} (μ:Measure (PhaseX d)) (F:PhysicalH d) (t:ℝ) :
 (∫x,wignerPhase ((t:ℂ)•F) ((t:ℂ)•F) x ∂μ).re=t^2*(∫x,wignerPhase F F x ∂μ).re := by
  have hw (x:PhaseX d):wignerPhase ((t:ℂ)•F) ((t:ℂ)•F) x=((t^2:ℝ):ℂ)*wignerPhase F F x := by
    simp only [literalHilbert,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.ofReal_pow]
    ring
  simp_rw [hw]
  rw [integral_const_mul,Complex.re_ofReal_mul]
theorem normalize_wigner_large {d:ℕ} (μ:Measure (PhaseX d)) (F:PhysicalH d) {M:ℝ}
  (hm:0≤M) (h:M*‖F‖^2<(∫x,wignerPhase F F x ∂μ).re) :
  ∃G:PhysicalH d,‖G‖=1 ∧ M<(∫x,wignerPhase G G x ∂μ).re := by
  have hF:‖F‖≠0 := by
    intro hz
    have hzero:F=0:=norm_eq_zero.mp hz
    simp [hzero,literalHilbert] at h
  let c:=‖F‖⁻¹
  use (c:ℂ)•F
  constructor
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by dsimp [c];positivity),inv_mul_cancel₀ hF]
  · rw [real_scale_mass];dsimp [c]
    rw [inv_pow,inv_mul_eq_div]
    exact (lt_div_iff₀ (sq_pos_of_ne_zero hF)).mpr h
#print axioms normalize_wigner_large
end
end Flandrin