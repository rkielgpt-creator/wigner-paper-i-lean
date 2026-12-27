module
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import RidgeOperator
public import StripAnalytic

@[expose] public section

/-! Finite weak integrals of physical operators, including the planar localization. -/
noncomputable section
namespace Wigner.Strip.Interior
open Wigner.Fock MeasureTheory Filter Topology Real InnerProductSpace
open scoped SchwartzMap

theorem schwartz_sequence (f : WaveSpace) :
    ∃ s : ℕ → 𝓢(ℝ, ℂ), Tendsto (fun n => (s n).toLp 2 volume) atTop (𝓝 f) := by
  have hd := SchwartzMap.denseRange_toLpCLM (F := ℂ) (p := 2) (μ := (volume : Measure ℝ))
    (by norm_num)
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp (hd f)
  choose s hs using hu
  exact ⟨s, by rw [← funext hs] at hl; exact hl⟩

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {A : X → WaveSpace →L[ℂ] WaveSpace} {M : ℝ}
  (hM : ∀ t, ‖A t‖ ≤ M)
  (hi : ∀ f g : WaveSpace, Integrable (fun t => inner ℂ g (A t f)) μ)

omit [MeasurableSpace X] in
include hM in
theorem weak_bound (f g : WaveSpace) (t : X) :
    ‖inner ℂ g (A t f)‖ ≤ M * ‖g‖ * ‖f‖ := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mul_comm M, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((A t).le_of_opNorm_le (hM t) f) (norm_nonneg _)

include hM in
theorem weak_integral_bound (f g : WaveSpace) :
    ‖∫ t, inner ℂ g (A t f) ∂μ‖ ≤ (μ.real Set.univ * M) * ‖g‖ * ‖f‖ := by
  refine (norm_integral_le_of_norm_le (integrable_const _)
    (Eventually.of_forall (weak_bound hM f g))).trans ?_
  rw [integral_const, smul_eq_mul]
  exact le_of_eq (by ring)

def weakForm : WaveSpace →ₗ⋆[ℂ] WaveSpace →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun g f => ∫ t, inner ℂ g (A t f) ∂μ)
    (by intro g k f; simp only [inner_add_left]; exact integral_add (hi f g) (hi f k))
    (by intro c g f; simp only [inner_smul_left, integral_const_mul, smul_eq_mul])
    (by intro g f k; simp only [map_add, inner_add_right]; exact integral_add (hi f g) (hi k g))
    (by intro c g f; simp only [map_smul, inner_smul_right, integral_const_mul,
        smul_eq_mul, RingHom.id_apply])

def weakIntegral : WaveSpace →L[ℂ] WaveSpace :=
  ContinuousLinearMap.adjoint (continuousLinearMapOfBilin
    ((weakForm hi).mkContinuous₂ (μ.real Set.univ * M)
      (fun g f => weak_integral_bound hM f g)))

theorem weakIntegral_inner (f g : WaveSpace) :
    inner ℂ g (weakIntegral hM hi f) = ∫ t, inner ℂ g (A t f) ∂μ := by
  rw [weakIntegral, ContinuousLinearMap.adjoint_inner_right, continuousLinearMapOfBilin_apply]
  rfl

theorem weakIntegral_norm (h0 : 0 ≤ M) :
    ‖weakIntegral hM hi‖ ≤ μ.real Set.univ * M := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  let u := weakIntegral hM hi f
  by_cases hu : u = 0
  · change ‖u‖ ≤ _
    rw [hu, norm_zero]
    positivity
  have hv := weak_integral_bound (μ := μ) hM f u
  rw [← weakIntegral_inner hM hi, show weakIntegral hM hi f = u from rfl,
    inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
    sq, mul_right_comm (μ.real Set.univ * M)] at hv
  exact le_of_mul_le_mul_right hv (norm_pos_iff.mpr hu)

def pointOperator (h : ℝ) (z : ℂ) : WaveSpace →L[ℂ] WaveSpace :=
  ((π : ℂ) * h)⁻¹ • (parityIsometry h z.re z.im).toContinuousLinearMap

private theorem point_inner (h : ℝ) (f g : WaveSpace) (z : ℂ) :
    inner ℂ g (pointOperator h z f) = wignerLp h f g z := by
  change inner ℂ g (((π : ℂ) * h)⁻¹ • parityIsometry h z.re z.im f) = _
  rw [inner_smul_right, wignerLp_inner]
  let P := parityIsometry h z.re z.im
  change _ * inner ℂ g (P f) = _ * inner ℂ (P g) f
  rw [← P.inner_map_map g (P f), show P (P f) = f from parity_involutive h z.re z.im f]

variable {h : ℝ} (hh : 0 < h) {K : Set ℂ} (hk : IsCompact K)

include hh in
theorem point_norm (z : ℂ) : ‖pointOperator h z‖ ≤ (π*h)⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  change ‖((π : ℂ) * h)⁻¹ • parityIsometry h z.re z.im f‖ ≤ _
  rw [norm_smul, norm_inv,
    ← Complex.ofReal_mul, Complex.norm_of_nonneg (by positivity)]
  rw [LinearIsometry.norm_map]

include hh hk in
theorem point_integrable (f g : WaveSpace) :
    IntegrableOn (fun z => inner ℂ g (pointOperator h z f)) K volume := by
  simp_rw [point_inner]
  exact (wignerLp_continuous hh f g).continuousOn.integrableOn_compact hk

def localization : WaveSpace →L[ℂ] WaveSpace :=
  haveI : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  weakIntegral (point_norm hh) (point_integrable hh hk)

theorem localization_inner (f g : WaveSpace) :
    inner ℂ g (localization hh hk f) = ∫ z in K, wignerLp h f g z := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  refine (weakIntegral_inner (point_norm hh) (point_integrable hh hk) f g).trans ?_
  simp_rw [point_inner]

#print axioms schwartz_sequence
#print axioms weakIntegral_norm
#print axioms localization_inner
end Wigner.Strip.Interior
