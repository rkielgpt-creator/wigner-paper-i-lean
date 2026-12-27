module
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import CoherentAnalysis

@[expose] public section

/-! Physical coherent quantization by compression of multiplication.
The ridge theorem is an equality of bounded operators. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Topology
open scoped ComplexConjugate

section Multiplication
variable {h : ℝ} {a : ℂ → ℂ} (ha : Measurable a) {A : ℝ} (hA : ∀ z, ‖a z‖ ≤ A)

include ha hA in
theorem planeMul_memLp (f : CoherentSpace h) :
    MemLp (fun z => a z * f z) 2 (coherentMeasure h) := by
  apply (Lp.memLp f).of_le_mul (c := A)
    (ha.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
  filter_upwards with z
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (hA z) (norm_nonneg _)

def planeMul (f : CoherentSpace h) : CoherentSpace h :=
  (planeMul_memLp ha hA f).toLp _

private theorem planeMul_ae (f : CoherentSpace h) :
    ⇑(planeMul ha hA f) =ᵐ[coherentMeasure h] fun z => a z * f z :=
  (planeMul_memLp ha hA f).coeFn_toLp

def planeMulLinear : CoherentSpace h →ₗ[ℂ] CoherentSpace h where
  toFun := planeMul ha hA
  map_add' f g := by
    apply Lp.ext
    filter_upwards [planeMul_ae ha hA (f+g), planeMul_ae ha hA f, planeMul_ae ha hA g,
      Lp.coeFn_add (planeMul ha hA f) (planeMul ha hA g), Lp.coeFn_add f g]
      with z h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₄, Pi.add_apply, h₂, h₃, h₅, Pi.add_apply, mul_add]
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [planeMul_ae ha hA (c • g), planeMul_ae ha hA g,
      Lp.coeFn_smul c (planeMul ha hA g), Lp.coeFn_smul c g] with z h₁ h₂ h₃ h₄
    rw [h₁, RingHom.id_apply, h₃, Pi.smul_apply, h₂, h₄, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_left_comm]

theorem planeMul_bound (f : CoherentSpace h) :
    ‖planeMulLinear ha hA f‖ ≤ A * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [planeMul_ae ha hA f] with z hz
  change ‖planeMul ha hA f z‖ ≤ _
  rw [hz, norm_mul]
  exact mul_le_mul_of_nonneg_right (hA z) (norm_nonneg _)

def coherentMultiplier : CoherentSpace h →L[ℂ] CoherentSpace h :=
  (planeMulLinear ha hA).mkContinuous A (planeMul_bound ha hA)

theorem coherentMultiplier_ae (f : CoherentSpace h) :
    ⇑(coherentMultiplier ha hA f) =ᵐ[coherentMeasure h] fun z => a z * f z :=
  planeMul_ae ha hA f

theorem coherentMultiplier_bound (f : CoherentSpace h) :
    ‖coherentMultiplier ha hA f‖ ≤ A * ‖f‖ := planeMul_bound ha hA f

end Multiplication

variable {h : ℝ} (hh : 0 < h) {a : ℂ → ℂ} (ha : Measurable a) {A : ℝ}
  (hA : ∀ z, ‖a z‖ ≤ A)

def coherentToeplitz : WaveSpace →L[ℂ] WaveSpace :=
  let V := (coherentAnalysis hh).toContinuousLinearMap
  (ContinuousLinearMap.adjoint V).comp ((coherentMultiplier ha hA).comp V)

theorem coherentToeplitz_inner (f g : WaveSpace) :
    inner ℂ g (coherentToeplitz hh ha hA f) =
      ∫ z, a z * (coherentV hh f z * conj (coherentV hh g z)) ∂coherentMeasure h := by
  simp only [coherentToeplitz, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    LinearIsometry.coe_toContinuousLinearMap, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coherentMultiplier_ae ha hA (coherentAnalysis hh f),
    coherentAnalysis_ae hh f, coherentAnalysis_ae hh g] with z hm hf hg
  rw [RCLike.inner_apply, hm, hf, hg, mul_assoc]

theorem coherentToeplitz_norm : ‖coherentToeplitz hh ha hA‖ ≤ A := by
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hA 0))
  intro f
  let V := (coherentAnalysis hh).toContinuousLinearMap
  let u := coherentMultiplier ha hA (coherentAnalysis hh f)
  refine ((ContinuousLinearMap.adjoint V).le_of_opNorm_le (c := 1) ?_ u).trans ?_
  · rw [LinearIsometryEquiv.norm_map]
    exact (coherentAnalysis hh).norm_toContinuousLinearMap_le
  rw [one_mul]
  simpa only [LinearIsometry.norm_map] using
    coherentMultiplier_bound ha hA (coherentAnalysis hh f)

theorem coherentRidge_measurable {j : ℝ → ℂ} (hj : Measurable j) (t : ℝ) :
    Measurable (fun z => j (lineProjection t z)) :=
  hj.comp (show Continuous (lineProjection t) by unfold lineProjection; fun_prop).measurable

theorem coherentToeplitz_ridge {j : ℝ → ℂ} (hj : Measurable j) {M : ℝ}
    (hM : ∀ x, ‖j x‖ ≤ M) (t : ℝ) :
    coherentToeplitz hh (coherentRidge_measurable hj t) (fun z => hM (lineProjection t z)) =
      ridgeOperator (vacuumSmear_measurable hj h) (vacuumSmear_bound hh hM) hh t := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  rw [coherentToeplitz_inner, coherentV_ridge_inner hh hj hM]

#print axioms coherentToeplitz_inner
#print axioms coherentToeplitz_norm
#print axioms coherentToeplitz_ridge
end Wigner.Fock
