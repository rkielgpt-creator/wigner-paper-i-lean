module
public import OpposingCenterWindow

@[expose] public section

/-!
Paper I supplement, center of Proposition 6.1. Quadratic-phase packets
in four dimensions. The estimate retains the dilation ratio and uses
the smaller length for the rescaled phase, with no restriction on the
linear terms.
-/
noncomputable section
namespace Flandrin.OpposingCenter
open MeasureTheory Real Set
open Flandrin.OpposingCutoff
open scoped RealInnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def packet (l a : ℝ) (w v : V) : ℂ :=
  Complex.ofReal ((l^2)⁻¹) * Complex.ofReal (window (l⁻¹ • v)) *
    wave (a*‖v‖^2 + ⟪w,v⟫)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem window_nonneg (v : V) : 0 ≤ window v := by
  unfold window
  positivity

theorem window_sq_integrable (hd : Module.finrank ℝ V = 4) :
    Integrable (fun v : V => (window v)^2) := by
  refine (density_integrable hd 1 0 (0:V)).norm.congr (ae_of_all _ fun v => ?_)
  simp only [integralDensity,norm_mul,norm_wave,mul_one,one_smul,
    Complex.norm_of_nonneg (window_nonneg _),sq]

theorem packet_memLp (hd : Module.finrank ℝ V = 4) {l : ℝ} (hl : 0 < l) (a : ℝ) (w : V) :
    MemLp (packet l a w) 2 := by
  have hc : Continuous (packet l a w) := by
    unfold packet window wave
    fun_prop (disch:=intro x; positivity)
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  have hi := (window_sq_integrable hd).comp_smul (inv_ne_zero hl.ne')
  refine (hi.const_mul (((l^2)⁻¹)^2)).congr (ae_of_all _ fun v => ?_)
  simp only [packet,norm_mul,norm_wave,Complex.norm_of_nonneg (window_nonneg _),
    Complex.norm_of_nonneg (by positivity : 0 ≤ (l^2)⁻¹),mul_one,mul_pow]

theorem conj_wave (a : ℝ) : conj (wave a) = wave (-a) := by
  simp only [wave,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    Complex.ofReal_neg,neg_mul,mul_neg]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem rescaled_packets {l : ℝ} (hl : 0 < l) (m a b : ℝ) (w z v : V) :
    inner ℂ (packet l a w (l • v)) (packet m b z (l • v)) =
      (( (l^2)⁻¹ * (m^2)⁻¹ : ℝ) : ℂ) *
        integralDensity (l/m) (l^2*(b-a)) (l • (z-w)) v := by
  rw [RCLike.inner_apply',Complex.ofReal_mul]
  simp only [packet,map_mul,Complex.conj_ofReal,conj_wave,integralDensity,
    inv_smul_smul₀ hl.ne',smul_smul,inv_mul_eq_div,norm_smul,Real.norm_eq_abs,
    abs_of_pos hl,inner_smul_right,real_inner_smul_left,inner_sub_left]
  rw [show l^2*(b-a)*‖v‖^2 + l*(⟪z,v⟫-⟪w,v⟫) =
    -(a*(l*‖v‖)^2+l*⟪w,v⟫) + (b*(l*‖v‖)^2+l*⟪z,v⟫) by ring,
    wave_add (-(a*(l*‖v‖)^2+l*⟪w,v⟫))]
  ring

def vector (hd : Module.finrank ℝ V = 4) (l a : ℝ) (w : V) (hl : 0 < l) :
    Lp ℂ 2 (volume : Measure V) :=
  (packet_memLp hd hl a w).toLp (packet l a w)

theorem gram_identity (hd : Module.finrank ℝ V = 4) {l m : ℝ} (hl : 0 < l)
    (hm : 0 < m) (a b : ℝ) (w z : V) :
    inner ℂ (vector hd l a w hl) (vector hd m b z hm) =
      Complex.ofReal ((l/m)^2) * ∫ v, integralDensity (l/m) (l^2*(b-a)) (l • (z-w)) v := by
  have he : inner ℂ (vector hd l a w hl) (vector hd m b z hm) =
      ∫ v, inner ℂ (packet l a w v) (packet m b z v) := by
    rw [L2.inner_def,vector,vector]
    apply integral_congr_ae
    filter_upwards [(packet_memLp hd hl a w).coeFn_toLp,
      (packet_memLp hd hm b z).coeFn_toLp] with v h₁ h₂
    rw [h₁,h₂]
  have hs := Measure.integral_comp_inv_smul volume
    (fun v => inner ℂ (packet l a w (l • v)) (packet m b z (l • v))) l
  simp only [smul_inv_smul₀ hl.ne',hd,abs_of_pos (by positivity : 0 < l^4),
    rescaled_packets hl,integral_const_mul,Complex.real_smul] at hs
  rw [he,hs,← mul_assoc,← Complex.ofReal_mul]
  have hq : l^4*((l^2)⁻¹*(m^2)⁻¹) = (l/m)^2 := by field_simp
  rw [hq]

theorem gram_bound (hd : Module.finrank ℝ V = 4) {l m : ℝ} (hl : 0 < l)
    (hm : 0 < m) (a b : ℝ) (w z : V) :
    ‖inner ℂ (vector hd l a w hl) (vector hd m b z hm)‖ ≤
      (l/m)^2 * ((13*π^2/6) / (1 + l^2*|b-a|)^2) := by
  rw [gram_identity hd hl hm,norm_mul,Complex.norm_of_nonneg (sq_nonneg _)]
  have h := window_oscillation hd (l/m) (l^2*(b-a)) (l • (z-w))
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)] at h
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

#print axioms packet_memLp
#print axioms gram_identity
#print axioms gram_bound
end Flandrin.OpposingCenter
