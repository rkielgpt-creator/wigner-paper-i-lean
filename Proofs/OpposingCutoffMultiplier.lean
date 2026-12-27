module
public import OpposingCutoffPair

@[expose] public section

/-!
Paper I supplement, Lemma 6.3. This translated convolution has
Fourier symbol Q(t ξ) in the Mathlib normalization. To write the
paper's angular symbol Q₀(D/L), take Q(ξ) = Q₀(2π ξ), t = L⁻¹.
-/
noncomputable section
namespace Flandrin.OpposingCutoff
open MeasureTheory Filter FourierTransform Real Topology LineDeriv
open scoped SchwartzMap RealInnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def multiplier (Q : 𝓢(V,ℂ)) (t : ℝ) (f : V → ℂ) (x : V) : ℂ :=
  ∫ w, (𝓕 Q) w * f (x + t • w)

theorem wave_add (u v : ℝ) : wave (u + v) = wave u * wave v := by
  rw [wave,wave,wave,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem wave_continuous : Continuous wave := by
  unfold wave
  fun_prop

variable (Q : 𝓢(V,ℂ)) (t : ℝ) {f : V → ℂ}

theorem kernel_integrable (hc : Continuous f) (hi : Integrable f) :
    Integrable (fun p : V × V => (𝓕 Q) p.1 * f (p.2 + t • p.1))
      (volume.prod volume) := by
  have hq := (𝓕 Q).continuous
  have hm : Continuous (fun p : V × V => (𝓕 Q) p.1 * f (p.2 + t • p.1)) := by fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · exact ae_of_all _ fun w => (hi.comp_add_right (t • w)).const_mul ((𝓕 Q) w)
  · simp only [norm_mul, integral_const_mul]
    exact ((𝓕 Q).integrable.norm.mul_const (∫ x, ‖f x‖)).congr
      (ae_of_all _ fun w => congrArg (fun u => ‖(𝓕 Q) w‖ * u)
        (integral_add_right_eq_self (fun x => ‖f x‖) (t • w)).symm)

theorem multiplier_integrable (hc : Continuous f) (hi : Integrable f) :
    Integrable (multiplier Q t f) :=
  (kernel_integrable Q t hc hi).integral_prod_right

theorem fourier_translate (f : V → ℂ) (w ξ : V) :
    (∫ x, wave (-2*π*⟪x,ξ⟫) * f (x+t • w)) =
      wave (2*π*⟪w,t • ξ⟫) * (𝓕 f) ξ := by
  have hr : (𝓕 f) ξ = ∫ x, wave (-2*π*⟪x+t • w,ξ⟫) * f (x+t • w) := by
    rw [Real.fourier_eq', integral_add_right_eq_self
      (fun x => wave (-2*π*⟪x,ξ⟫) * f x) (t • w)]
    simp only [smul_eq_mul, wave]
  rw [hr,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change wave (-2*π*⟪x,ξ⟫) * f (x+t • w) =
    wave (2*π*⟪w,t • ξ⟫) * (wave (-2*π*⟪x+t • w,ξ⟫) * f (x+t • w))
  rw [← mul_assoc, ← wave_add,inner_smul_right,inner_add_left,
    real_inner_smul_left]
  congr 2
  ring

theorem multiplier_fourier (hc : Continuous f) (hi : Integrable f) (ξ : V) :
    (𝓕 (multiplier Q t f)) ξ = Q (t • ξ) * (𝓕 f) ξ := by
  have he : Q (t • ξ) = ∫ w, wave (2*π*⟪w,t • ξ⟫) * (𝓕 Q) w := by
    have e := congrArg (fun q : 𝓢(V,ℂ) => q (t • ξ))
      (fourierInv_fourier_eq (F:=𝓢(V,ℂ)) Q)
    simpa only [SchwartzMap.fourierInv_coe,Real.fourierInv_eq',smul_eq_mul,wave] using e.symm
  let F (x w : V) := wave (-2*π*⟪x,ξ⟫) * ((𝓕 Q) w * f (x + t • w))
  have h₁ : Continuous (fun p : V × V => wave (-2*π*⟪p.1,ξ⟫)) :=
    wave_continuous.comp (by fun_prop)
  have h₂ : Integrable (Function.uncurry F) (volume.prod volume) :=
    (kernel_integrable Q t hc hi).swap.bdd_mul h₁.aestronglyMeasurable
      (ae_of_all _ fun p => (norm_wave _).le)
  calc
    (𝓕 (multiplier Q t f)) ξ = ∫ x, ∫ w, F x w := by
      rw [Real.fourier_eq']
      simp only [F,integral_const_mul,multiplier,wave,smul_eq_mul]
    _ = ∫ w, ∫ x, F x w := integral_integral_swap h₂
    _ = Q (t • ξ) * (𝓕 f) ξ := by
      rw [he,← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      change (∫ x, F x w) = wave (2*π*⟪w,t • ξ⟫) * (𝓕 Q) w * (𝓕 f) ξ
      simp only [F,mul_left_comm _ ((𝓕 Q) w),integral_const_mul]
      rw [fourier_translate]
      ring

#print axioms multiplier_integrable
#print axioms multiplier_fourier
end Flandrin.OpposingCutoff
