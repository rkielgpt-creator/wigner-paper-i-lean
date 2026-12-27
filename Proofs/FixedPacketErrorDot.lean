module
public import FixedPacketFrequencyDot

@[expose] public section

noncomputable section
namespace WignerPaperIFixedPacket
open scoped SchwartzMap ComplexConjugate
open MeasureTheory Filter Set Real Complex VectorFourier
open scoped FourierTransform ContDiff Topology RealInnerProductSpace BigOperators

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

section
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [CompleteSpace F]

def kernel (P : V → F) (ξ x : V) : F := phase ξ x • P ξ

theorem kernel_norm (P : V → F) (ξ x : V) : ‖kernel P ξ x‖ = ‖P ξ‖ := by
  simp [kernel, norm_smul, phase_norm]

theorem kernel_difference (P : V → F) (ξ η x : V) :
    ‖kernel P ξ x - kernel P η x‖ ≤ ‖P ξ - P η‖ +
      2 * Real.pi * ‖ξ - η‖ * ‖P η‖ * ‖x‖ := by
  have he : kernel P ξ x - kernel P η x =
      phase ξ x • (P ξ - P η) + (phase ξ x - phase η x) • P η := by
    unfold kernel
    simp [smul_sub, sub_smul, sub_add_sub_cancel]
  rw [he]
  calc
    _ ≤ ‖phase ξ x • (P ξ - P η)‖ + ‖(phase ξ x - phase η x) • P η‖ := norm_add_le _ _
    _ ≤ _ := by
      simp only [norm_smul, phase_norm, one_mul]
      have h := mul_le_mul_of_nonneg_right (phase_dist ξ η x) (norm_nonneg (P η))
      linarith only [h, show 2 * Real.pi * ‖ξ - η‖ * ‖x‖ * ‖P η‖ =
        2 * Real.pi * ‖ξ - η‖ * ‖P η‖ * ‖x‖ by ring]

end

section
omit [NormedSpace ℂ F] [CompleteSpace F]

def errorDensity (f : 𝓢(V,ℂ)) (P : V → F) (n : ℕ) (ξ : V) : ℝ :=
  ‖f ξ‖ * (‖P ξ - P (quantize n ξ)‖ +
    2 * Real.pi * ‖ξ - quantize n ξ‖ * ‖P (quantize n ξ)‖)

theorem error_nonneg (f : 𝓢(V,ℂ)) (P : V → F) (n : ℕ) (ξ : V) :
    0 ≤ errorDensity f P n ξ := by
  unfold errorDensity
  positivity

theorem error_measurable (f : 𝓢(V,ℂ)) (P : V → F)
    (hP : Continuous P) (n : ℕ) :
    AEStronglyMeasurable (errorDensity f P n) volume := by
  have hq := (quantize (V:=V) n).stronglyMeasurable
  have hp : StronglyMeasurable (fun ξ => P (quantize n ξ)) := hP.comp_stronglyMeasurable hq
  unfold errorDensity
  exact (f.continuous.stronglyMeasurable.norm.mul
    ((hP.stronglyMeasurable.sub hp).norm.add
      (((continuous_const.stronglyMeasurable.mul
        (continuous_id.stronglyMeasurable.sub hq).norm).mul hp.norm)))).aestronglyMeasurable

theorem error_tendsto_pointwise (f : 𝓢(V,ℂ)) (P : V → F)
    (hP : Continuous P) (ξ : V) :
    Tendsto (fun n => errorDensity f P n ξ) atTop (𝓝 0) := by
  have hq := quantize_tendsto ξ
  have hp := (hP.continuousAt.tendsto).comp hq
  have hd := ((tendsto_const_nhds (x := P ξ)).sub hp).norm
  have hqd := ((tendsto_const_nhds (x := ξ)).sub hq).norm
  dsimp [errorDensity]
  simpa using (tendsto_const_nhds (x := ‖f ξ‖)).mul
    (hd.add (((tendsto_const_nhds (x := 2 * Real.pi)).mul hqd).mul hp.norm))

def errorMajorant (f : 𝓢(V,ℂ)) (C : ℝ) (k : ℕ) (ξ : V) : ℝ :=
  (C * (1 + 2^k)) * (‖ξ‖^k * ‖f ξ‖) +
  (2 * Real.pi * C * 2^k) * (‖ξ‖^(k+1) * ‖f ξ‖)

theorem error_majorant_integrable (f : 𝓢(V,ℂ)) (C : ℝ) (k : ℕ) :
    Integrable (errorMajorant f C k) := by
  exact ((f.integrable_pow_mul volume k).const_mul (C * (1 + 2^k))).add
    ((f.integrable_pow_mul volume (k+1)).const_mul (2 * Real.pi * C * 2^k))

theorem error_bound (f : 𝓢(V,ℂ)) (P : V → F) (C : ℝ) (hC : 0 ≤ C) (k n : ℕ)
    (hP : ∀ ξ, ‖P ξ‖ ≤ C * ‖ξ‖^k) (ξ : V) :
    errorDensity f P n ξ ≤ errorMajorant f C k ξ := by
  have hq : ‖P (quantize n ξ)‖ ≤ C * (2 * ‖ξ‖)^k :=
    (hP _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (quantize_norm n ξ) _) hC)
  have hd : ‖P ξ - P (quantize n ξ)‖ ≤ C * ‖ξ‖^k + C * (2 * ‖ξ‖)^k :=
    (norm_sub_le _ _).trans (add_le_add (hP _) hq)
  have he : 2 * Real.pi * ‖ξ - quantize n ξ‖ * ‖P (quantize n ξ)‖ ≤
      2 * Real.pi * ‖ξ‖ * (C * (2 * ‖ξ‖)^k) := by
    gcongr
    · exact quantize_dist n ξ
  unfold errorDensity errorMajorant
  calc
    _ ≤ ‖f ξ‖ * ((C * ‖ξ‖^k + C * (2 * ‖ξ‖)^k) +
      (2 * Real.pi * ‖ξ‖ * (C * (2 * ‖ξ‖)^k))) :=
        mul_le_mul_of_nonneg_left (add_le_add hd he) (norm_nonneg _)
    _ = _ := by rw [mul_pow, pow_succ]; ring

def errorMass (f : 𝓢(V,ℂ)) (P : V → F) (n : ℕ) : ℝ :=
  ∫ ξ, errorDensity f P n ξ

theorem errorMass_nonneg (f : 𝓢(V,ℂ)) (P : V → F) (n : ℕ) :
    0 ≤ errorMass f P n := integral_nonneg (error_nonneg f P n)

theorem errorMass_tendsto (f : 𝓢(V,ℂ)) (P : V → F) (hPc : Continuous P)
    (C : ℝ) (hC : 0 ≤ C) (k : ℕ) (hP : ∀ ξ, ‖P ξ‖ ≤ C * ‖ξ‖^k) :
    Tendsto (errorMass f P) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence
    (F := errorDensity f P) (f := fun _ : V => (0:ℝ)) (μ:=volume)
    (errorMajorant f C k) (error_measurable f P hPc) (error_majorant_integrable f C k)
    (fun n => Eventually.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (error_nonneg f P n ξ)]
      exact error_bound f P C hC k n hP ξ)
    (Eventually.of_forall (error_tendsto_pointwise f P hPc))
  change Tendsto (fun n => errorMass f P n) atTop (𝓝 0)
  simpa [errorMass] using h

theorem error_integrable (f : 𝓢(V,ℂ)) (P : V → F) (hPc : Continuous P)
    (C : ℝ) (hC : 0 ≤ C) (k n : ℕ) (hP : ∀ ξ, ‖P ξ‖ ≤ C * ‖ξ‖^k) :
    Integrable (errorDensity f P n) := by
  apply (error_majorant_integrable f C k).mono' (error_measurable f P hPc n)
  exact Eventually.of_forall fun ξ => by
    rw [Real.norm_of_nonneg (error_nonneg f P n ξ)]
    exact error_bound f P C hC k n hP ξ

end

omit [CompleteSpace F] in
theorem kernel_integrable (f : 𝓢(V,ℂ)) (P : V → F) (hPc : Continuous P)
    (C : ℝ) (_hC : 0 ≤ C) (k : ℕ) (hP : ∀ ξ, ‖P ξ‖ ≤ C * ‖ξ‖^k) (x : V) :
    Integrable (fun ξ => f ξ • kernel P ξ x) := by
  have hK : Continuous (fun ξ => kernel P ξ x) := by
    have hφ : Continuous fun ξ => phase ξ x := by
      simp only [phase, real_inner_comm x]
      exact phase_cont x
    exact hφ.smul hPc
  apply ((f.integrable_pow_mul volume k).const_mul C).mono'
    ((f.continuous.smul hK).aestronglyMeasurable)
  exact Eventually.of_forall fun ξ => by
    change ‖f ξ • kernel P ξ x‖ ≤ _
    rw [norm_smul, kernel_norm]
    calc
      _ ≤ ‖f ξ‖ * (C * ‖ξ‖^k) := mul_le_mul_of_nonneg_left (hP ξ) (norm_nonneg _)
      _ = _ := by ring

omit [CompleteSpace F] in
theorem quantized_kernel_integrable (f : 𝓢(V,ℂ)) (P : V → F)
    (hPc : Continuous P) (C : ℝ) (hC : 0 ≤ C) (k n : ℕ)
    (hP : ∀ ξ, ‖P ξ‖ ≤ C * ‖ξ‖^k) (x : V) :
    Integrable (fun ξ => f ξ • kernel P (quantize n ξ) x) := by
  have hK : Continuous (fun ξ => kernel P ξ x) := by
    have hφ : Continuous fun ξ => phase ξ x := by
      simp only [phase, real_inner_comm x]
      exact phase_cont x
    exact hφ.smul hPc
  have hM : AEStronglyMeasurable (fun ξ => f ξ • kernel P (quantize n ξ) x) volume :=
    f.continuous.aestronglyMeasurable.smul
      (hK.comp_stronglyMeasurable (quantize (V:=V) n).stronglyMeasurable).aestronglyMeasurable
  apply ((f.integrable_pow_mul volume k).const_mul (C * 2^k)).mono' hM
  exact Eventually.of_forall fun ξ => by
    rw [norm_smul, kernel_norm]
    calc
      _ ≤ ‖f ξ‖ * (C * ‖quantize n ξ‖^k) :=
        mul_le_mul_of_nonneg_left (hP _) (norm_nonneg _)
      _ ≤ ‖f ξ‖ * (C * (2 * ‖ξ‖)^k) := by gcongr; exact quantize_norm n ξ
      _ = _ := by rw [mul_pow]; ring

omit [CompleteSpace F] in
/-- Quantized Fourier integrals converge uniformly after paying one power
of the spatial norm. This holds simultaneously for each derivative tensor. -/
theorem quantized_kernel_bound (f : 𝓢(V,ℂ)) (P : V → F) (hPc : Continuous P)
    (C : ℝ) (hC : 0 ≤ C) (k n : ℕ) (hP : ∀ ξ, ‖P ξ‖ ≤ C * ‖ξ‖^k) (x : V) :
    ‖(∫ ξ, f ξ • kernel P ξ x) -
      (∫ ξ, f ξ • kernel P (quantize n ξ) x)‖ ≤ (1+‖x‖) * errorMass f P n := by
  have hi := kernel_integrable f P hPc C hC k hP x
  have hj := quantized_kernel_integrable f P hPc C hC k n hP x
  rw [← integral_sub hi hj]
  calc
    _ ≤ ∫ ξ, ‖f ξ • kernel P ξ x - f ξ • kernel P (quantize n ξ) x‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ ξ, (1+‖x‖) * errorDensity f P n ξ := by
      apply integral_mono (hi.sub hj).norm
        ((error_integrable f P hPc C hC k n hP).const_mul _)
      intro ξ
      simp only [Pi.sub_apply]
      rw [← smul_sub, norm_smul]
      unfold errorDensity
      have hd := kernel_difference P ξ (quantize n ξ) x
      calc
        _ ≤ ‖f ξ‖ * (‖P ξ - P (quantize n ξ)‖ +
            2 * Real.pi * ‖ξ - quantize n ξ‖ * ‖P (quantize n ξ)‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left hd (norm_nonneg _)
        _ ≤ _ := by
          have hp : 0 ≤ ‖f ξ‖ := norm_nonneg _
          have hq : 0 ≤ ‖P ξ - P (quantize n ξ)‖ := norm_nonneg _
          have hr : 0 ≤ 2 * Real.pi * ‖ξ - quantize n ξ‖ * ‖P (quantize n ξ)‖ := by positivity
          nlinarith [mul_nonneg hp hq, mul_nonneg hp hr,
            mul_nonneg (mul_nonneg hp hq) (norm_nonneg x)]
    _ = _ := by rw [integral_const_mul]; rfl

end WignerPaperIFixedPacket
end
