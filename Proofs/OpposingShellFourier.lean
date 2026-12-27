module
public import OpposingShellPlancherel

@[expose] public section

noncomputable section
namespace Flandrin.OpposingShell
open Real Finset
open scoped ComplexConjugate InnerProductSpace
variable {ι κ τ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory ContinuousLinearMap
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable {R k M : ℝ} {w : ℕ}

open FourierTransform SchwartzMap
open scoped ContDiff

def twist (m : X → ℂ) (x w : X) : ℂ := Real.fourierChar ⟪w,x⟫_ℝ • m w

theorem twist_integrable {m : X → ℂ} (hm : Integrable m) (x : X) :
    Integrable (twist m x) := by
  unfold twist
  simpa only [inner_neg_right,neg_neg] using
    ((Real.fourierIntegral_convergent_iff (f:=m) (-x)).mpr hm)

theorem twist_fourier (m : X → ℂ) (x y : X) :
    𝓕 (twist m x) y = 𝓕⁻ m (x-y) := by
  rw [Real.fourier_eq,Real.fourierInv_eq]
  apply integral_congr_ae
  exact ae_of_all _ fun w => by
    simp only [twist,Circle.smul_def,smul_eq_mul]
    rw [← mul_assoc,← Circle.coe_mul,← Real.fourierChar.map_add_eq_mul,
      inner_sub_right,sub_eq_add_neg,add_comm]

theorem transform_product {m f : X → ℂ} (hm : Integrable m)
    (hf : Integrable f) (x : X) :
    𝓕⁻ (fun w => m w * 𝓕 f w) x = ∫ y, 𝓕⁻ m (x-y) * f y := by
  have h := fourier_swap (twist_integrable hm x) hf
  simp only [smul_eq_mul,twist_fourier] at h
  rw [h,Real.fourierInv_eq]
  simp only [twist,Circle.smul_def,smul_eq_mul,mul_assoc]

theorem symbol_product_integrable {m f : X → ℂ} (hm : Integrable m)
    (hf : Integrable f) : Integrable (fun w => m w * 𝓕 f w) := by
  apply (hm.norm.mul_const (∫ y, ‖f y‖)).mono'
    (hm.aestronglyMeasurable.mul (transform_continuous hf).aestronglyMeasurable)
  exact ae_of_all _ fun w => by
    simp only [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm f w) (norm_nonneg _)

/-- On L¹ ∩ L² the actual Plancherel multiplier has kernel 𝓕⁻m. -/
theorem freq_convolution {F : ℤ → Symbol X} (hF : ∀ q, Integrable (F q).value) :
    Convolution (fun q => freqOp (F q)) (fun q => 𝓕⁻ (F q).value) := by
  intro q g hg
  let u := (F q).action (pl X g)
  have hu : (fun w => u w) =ᵐ[volume]
      fun w => (F q).value w * 𝓕 (fun y => g y) w := by
    filter_upwards [(F q).ae_action (pl X g),pl_ae g hg] with w hw he
    exact hw.trans (congrArg ((F q).value w * ·) he)
  have hi : Integrable (fun w => u w) :=
    (symbol_product_integrable (hF q) hg).congr hu.symm
  change ∀ᵐ x, (pl X).symm u x = _
  filter_upwards [pl_inv_ae u hi] with x hx
  rw [hx,Real.fourierInv_congr_ae hu,transform_product (hF q) hg]

theorem fourier_escape [Nontrivial X] {P P' F : ℤ → Symbol X}
    {a b C : ℝ} {N : ℕ} (hF : ∀ q, Integrable (F q).value)
    (hk : KernelDecay M C N (fun q => 𝓕⁻ (F q).value))
    (h : Enlarged P P' M a b) (hM : 0 < M) (hC : 0 ≤ C)
    (hd : Module.finrank ℝ X = 4) :
    Bessel (fun q => escape (posOp (P q)) (freqOp (F q)) (posOp (P' q)))
      (loss X b * rate C a M N * cost) :=
  off_position hk (freq_convolution hF) h hM hC hd

end Flandrin.OpposingShell
