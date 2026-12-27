module
public import CarrierSmoothWave
public import CarrierModPacket

@[expose] public section

/-! The normalized physical packet mixture for compactly supported
basis functions in Lemma 3.4. -/
noncomputable section
namespace Wigner.NegativeCorrection
open MeasureTheory Real Set Filter Topology Wigner.Fock Wigner.Oval
open scoped SchwartzMap

def mixtureConstant : ℂ := ((√(√π)/√(2*π) : ℝ):ℂ)

theorem mixtureConstant_ne_zero : mixtureConstant ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (by positivity)

private theorem smoothing_constant {σ : ℝ} (hσ : 0 < σ) :
    ((↑((√(2*π)*σ)⁻¹) : ℂ)) =
      (√σ:ℂ)⁻¹ * (mixtureConstant * (↑((√(√(π*σ^2)))⁻¹) : ℂ)) := by
  have hs : √(√(π*σ^2)) = √(√π) * √σ := by
    rw [sqrt_mul pi_pos.le,sqrt_sq hσ.le,sqrt_mul (sqrt_nonneg _)]
  unfold mixtureConstant
  rw [hs,← Complex.ofReal_inv,← Complex.ofReal_mul,← Complex.ofReal_mul]
  congr 1
  have hp : 0 < √(√π) := by positivity
  have hq : 0 < √(2*π) := by positivity
  have hr : 0 < √σ := by positivity
  field_simp
  rw [sq_sqrt hσ.le]

theorem translatedKernel_packet {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    translatedKernel σ y = (√σ:ℂ)⁻¹ • mixtureConstant •
      (modPacket σ y 0).toLp 2 (volume : Measure ℝ) := by
  rw [modPacket_toLp,centeredCarrier,dite_eq_left hσ,mul_zero,
    smul_smul,smul_smul,mul_assoc,← smoothing_constant hσ]
  apply Lp.ext
  filter_upwards [translatedKernel_ae σ y,
    Lp.coeFn_smul (↑((√(2*π)*σ)⁻¹) : ℂ) (flatGaussianWave (σ^2) (pow_pos hσ _) y 0),
    (flatGaussian_memLp (pow_pos hσ 2) y 0).coeFn_toLp] with t ht hs he
  rw [ht,hs,Pi.smul_apply,smul_eq_mul,smoothingKernel_apply hσ]
  have h : flatGaussianWave (σ^2) (pow_pos hσ _) y 0 t = flatGaussian (σ^2) y 0 t := he
  rw [h,flatGaussian,Complex.ofReal_zero,zero_mul,zero_mul,zero_div,add_zero,
    Complex.ofReal_exp]
  congr 2
  push_cast
  ring

/-- The packet weight is independent of the width. -/
theorem smoothCarrier_mixture {σ a : ℝ} (hσ : 0 < σ) (e : 𝓢(ℝ,ℂ))
    (he : Function.support (e : ℝ → ℂ) ⊆ Icc (-a) a) :
    (smoothCarrier σ e).toLp 2 (volume : Measure ℝ) =
      (√σ:ℂ)⁻¹ • ∫ y in Icc (-a) a,
        (mixtureConstant * e y) • (modPacket σ y 0).toLp 2 (volume : Measure ℝ) := by
  rw [smoothCarrier_toLp,← integral_smul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply integral_congr_ae
    filter_upwards with y
    rw [translatedKernel_packet hσ,smul_smul,smul_smul,smul_smul]
    congr 1
    ring
  · intro y hy
    have hz : e y = 0 := by
      by_contra h
      exact hy (he h)
    rw [hz,mul_zero,zero_smul,smul_zero]

#print axioms translatedKernel_packet
#print axioms smoothCarrier_mixture
end Wigner.NegativeCorrection
