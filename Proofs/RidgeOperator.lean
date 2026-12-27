module
public import AngularRidge

@[expose] public section

/-! Bounded angular ridge quantization as the unique extension of the Schwartz plane form. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Set Topology
open scoped ComplexConjugate SchwartzMap

variable {b : ℝ → ℂ} (hb : Measurable b) {M : ℝ} (hM : ∀ q : ℝ, ‖b q‖ ≤ M)

include hb hM in
theorem multiplier_memLp (f : WaveSpace) : MemLp (fun q => b q * f q) 2 := by
  apply (Lp.memLp f).of_le_mul (c := M)
    (hb.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
  filter_upwards with q
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (hM q) (norm_nonneg _)

def multLp (f : WaveSpace) := (multiplier_memLp hb hM f).toLp _

private theorem multLp_ae (f : WaveSpace) :
    ⇑(multLp hb hM f) =ᵐ[volume] fun q => b q * f q :=
  (multiplier_memLp hb hM f).coeFn_toLp

def multLinear : WaveSpace →ₗ[ℂ] WaveSpace where
  toFun := multLp hb hM
  map_add' f g := by
    apply Lp.ext
    filter_upwards [multLp_ae hb hM (f+g), multLp_ae hb hM f, multLp_ae hb hM g,
      Lp.coeFn_add (multLp hb hM f) (multLp hb hM g), Lp.coeFn_add f g] with q h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₄,Pi.add_apply,h₂,h₃,h₅,Pi.add_apply,mul_add]
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [multLp_ae hb hM (c • g), multLp_ae hb hM g,
      Lp.coeFn_smul c (multLp hb hM g), Lp.coeFn_smul c g] with q h₁ h₂ h₃ h₄
    rw [h₁,RingHom.id_apply,h₃,Pi.smul_apply,h₂,h₄,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      mul_left_comm]

theorem mult_bound (f : WaveSpace) : ‖multLinear hb hM f‖ ≤ M * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [multLp_ae hb hM f] with q hq
  change ‖multLp hb hM f q‖ ≤ _
  rw [hq,norm_mul]
  exact mul_le_mul_of_nonneg_right (hM q) (norm_nonneg _)

def positionMultiplier : WaveSpace →L[ℂ] WaveSpace :=
  (multLinear hb hM).mkContinuous M (mult_bound hb hM)

def ridgeOperator {h : ℝ} (hh : 0 < h) (t : ℝ) : WaveSpace →L[ℂ] WaveSpace :=
  (oscillatorRotation hh t).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((positionMultiplier hb hM).comp
      (oscillatorRotation hh t).toContinuousLinearEquiv.toContinuousLinearMap)

variable {h : ℝ} (hh : 0 < h) (t : ℝ)

theorem ridgeOperator_norm : ‖ridgeOperator hb hM hh t‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hM 0))
  intro f
  let R := oscillatorRotation hh t
  change ‖R.symm (positionMultiplier hb hM (R f))‖ ≤ M * ‖f‖
  rw [LinearIsometryEquiv.norm_map]
  exact (mult_bound hb hM (R f)).trans (by rw [LinearIsometryEquiv.norm_map])

theorem ridgeOperator_inner (f g : WaveSpace) :
    inner ℂ g (ridgeOperator hb hM hh t f) =
      ∫ q, b q * (oscillatorRotation hh t f q * conj (oscillatorRotation hh t g q)) := by
  let R := oscillatorRotation hh t
  change inner ℂ g (R.symm (positionMultiplier hb hM (R f))) = _
  rw [← R.inner_map_eq_flip, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multLp_ae hb hM (R f)] with q hq
  rw [RCLike.inner_apply, show positionMultiplier hb hM (R f) q = _ from hq, mul_assoc]

theorem ridgeOperator_plane (f g : 𝓢(ℝ, ℂ)) :
    inner ℂ (g.toLp 2) (ridgeOperator hb hM hh t (f.toLp 2)) =
      ∫ z : ℂ, b (lineProjection t z) * wigner h f g z.re z.im := by
  rw [ridgeOperator_inner, physical_angular_ridge hh t f g (ridgeSymbol_of_bounded hb hM)]
  rfl

theorem ridgeOperator_unique (A : WaveSpace →L[ℂ] WaveSpace)
    (hA : ∀ f g : 𝓢(ℝ, ℂ), inner ℂ (g.toLp 2) (A (f.toLp 2)) =
      ∫ z : ℂ, b (lineProjection t z) * wigner h f g z.re z.im) :
    A = ridgeOperator hb hM hh t := by
  have hd := SchwartzMap.denseRange_toLpCLM (F := ℂ) (p := 2) (μ := (volume : Measure ℝ))
    (by norm_num)
  apply DFunLike.coe_injective
  apply hd.equalizer A.continuous (ridgeOperator hb hM hh t).continuous
  funext f
  apply ext_inner_left ℂ
  have he : (fun g : WaveSpace => inner ℂ g (A (f.toLp 2))) =
      fun g => inner ℂ g (ridgeOperator hb hM hh t (f.toLp 2)) := by
    apply hd.equalizer (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    funext g
    exact (hA f g).trans (ridgeOperator_plane hb hM hh t f g).symm
  exact congrFun he

#print axioms ridgeOperator_norm
#print axioms ridgeOperator_inner
#print axioms ridgeOperator_plane
#print axioms ridgeOperator_unique
end Wigner.Fock
