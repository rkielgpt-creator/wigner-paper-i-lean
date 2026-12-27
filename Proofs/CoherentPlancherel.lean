module
public import HermiteRotation
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

/-! Pointwise Fourier integrals of L¹ ∩ L² functions satisfy complex Plancherel.
Identify the L² completion by compactly supported smooth tests. -/
noncomputable section
namespace Wigner.Fock
open MeasureTheory Filter Topology Real FourierTransform SchwartzMap
open scoped ComplexConjugate SchwartzMap

private def packetFourier : WaveSpace ≃ₗᵢ[ℂ] WaveSpace :=
  (fourierEquiv ℂ 𝓢(ℝ, ℂ)).extendOfIsometry
    (toLpCLM ℂ (E := ℝ) ℂ 2 volume) (toLpCLM ℂ (E := ℝ) ℂ 2 volume)
    (denseRange_toLpCLM ENNReal.ofNat_ne_top) (denseRange_toLpCLM ENNReal.ofNat_ne_top)
    norm_fourier_toL2_eq

private theorem packetFourier_schwartz (u : 𝓢(ℝ, ℂ)) :
    packetFourier (u.toLp 2) = (𝓕 u).toLp 2 := by
  apply LinearMap.extendOfNorm_eq
  · exact denseRange_toLpCLM ENNReal.ofNat_ne_top
  exact ⟨1, fun f => by rw [one_mul]; exact (norm_fourier_toL2_eq f).le⟩

private theorem test_inner (φ : 𝓢(ℝ, ℂ)) (f : WaveSpace) :
    inner ℂ (star (φ.toLp 2)) f = ∫ x, φ x * f x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star (φ.toLp 2), φ.coeFn_toLp (p := 2) (by norm_num)] with x hx hy
  rw [RCLike.inner_apply, hx, Pi.star_apply, hy, Complex.star_def, starRingEnd_self_apply, mul_comm]

private theorem packetFourier_flip (φ : 𝓢(ℝ, ℂ)) (f : WaveSpace) :
    (∫ x, φ x * packetFourier f x) = ∫ x, 𝓕 φ x * f x := by
  rw [← test_inner, ← test_inner]
  have he : (fun u : WaveSpace => inner ℂ (star (φ.toLp 2)) (packetFourier u)) =
            fun u : WaveSpace => inner ℂ (star ((𝓕 φ).toLp 2)) u := by
    apply (denseRange_toLpCLM (F := ℂ) (p := 2) (μ := (volume : Measure ℝ))
      (by norm_num)).equalizer (continuous_const.inner packetFourier.continuous)
        (continuous_const.inner continuous_id)
    funext u
    simp only [Function.comp_apply, toLpCLM_apply, id_eq]
    rw [packetFourier_schwartz, test_inner, test_inner]
    have ht (v w : 𝓢(ℝ, ℂ)) : (∫ x, v x * w.toLp 2 volume x) = ∫ x, v x • w x := by
      apply integral_congr_ae
      filter_upwards [w.coeFn_toLp (p := 2) (by norm_num)] with x hx
      rw [hx, smul_eq_mul]
    rw [ht, ht, integral_fourier_smul_eq]
  exact congrFun he f

private theorem packetFourier_ae {f : ℝ → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2) :
    ⇑(packetFourier (hf₂.toLp _)) =ᵐ[volume] 𝓕 f := by
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous continuous_fourierChar
    (innerSL ℝ).continuous₂ hf
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro g hg hs
  let φ : 𝓢(ℝ, ℂ) := (hs.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  simp_rw [Complex.real_smul]
  change (∫ x, φ x * packetFourier (hf₂.toLp _) x) = ∫ x, φ x * 𝓕 f x
  rw [packetFourier_flip]
  have he : (∫ x, 𝓕 φ x * f x) = ∫ x, φ x * 𝓕 f x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      continuous_fourierChar continuous_inner φ.integrable hf
  rw [← he]
  apply integral_congr_ae
  filter_upwards [hf₂.coeFn_toLp] with x hx
  rw [hx]

theorem packet_fourier_memLp {f : ℝ → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2) :
    MemLp (𝓕 f) 2 :=
  (Lp.memLp _).ae_eq (packetFourier_ae hf hf₂)

theorem packet_plancherel {f g : ℝ → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2)
    (hg : Integrable g) (hg₂ : MemLp g 2) :
    (∫ p, 𝓕 f p * conj (𝓕 g p)) = ∫ x, f x * conj (g x) := by
  have he := packetFourier.inner_map_map (hg₂.toLp _) (hf₂.toLp _)
  rw [L2.inner_def, L2.inner_def] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards [packetFourier_ae hf hf₂, packetFourier_ae hg hg₂] with x hx hy
    rw [RCLike.inner_apply, hx, hy]
  · apply integral_congr_ae
    filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp] with x hx hy
    rw [RCLike.inner_apply, hx, hy]

#print axioms packet_fourier_memLp
#print axioms packet_plancherel
end Wigner.Fock
