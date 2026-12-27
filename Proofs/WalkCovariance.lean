module
public import WalkBodyLaw
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-!
# Covariance of a uniform point of a planar body
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 11-17 at e006c634.
-/
noncomputable section
namespace Wigner.Walk
open MeasureTheory Real Filter Topology
variable {K : Set ℂ}

theorem bodyLaw_integrable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hk : IsCompact K) (hv : 0 < volume K) {f : ℂ → F} (hf : Continuous f) :
    Integrable f (bodyLaw K) :=
  (hf.continuousOn.integrableOn_compact hk).smul_measure (ENNReal.inv_ne_top.mpr hv.ne')

def bodyCov (hk : IsCompact K) (hv : 0 < volume K) : Module.End ℝ ℂ where
  toFun v := ∫ z, inner ℝ (z - bodyMean K) v • (z - bodyMean K) ∂bodyLaw K
  map_add' x y := by
    simp only [inner_add_right, add_smul]
    exact integral_add (bodyLaw_integrable hk hv (by fun_prop))
      (bodyLaw_integrable hk hv (by fun_prop))
  map_smul' r x := by
    simp only [inner_smul_right, mul_smul, RingHom.id_apply]
    exact integral_smul _ _

theorem bodyCov_inner (hk : IsCompact K) (hv : 0 < volume K) (v w : ℂ) :
    inner ℝ (bodyCov hk hv v) w =
      ∫ z, inner ℝ (z - bodyMean K) v * inner ℝ (z - bodyMean K) w ∂bodyLaw K := by
  change inner ℝ (∫ z, inner ℝ (z - bodyMean K) v • (z - bodyMean K) ∂bodyLaw K) w = _
  rw [real_inner_comm, ← integral_inner (bodyLaw_integrable hk hv (by fun_prop))]
  simp only [inner_smul_right, real_inner_comm w]

theorem bodyCov_symmetric (hk : IsCompact K) (hv : 0 < volume K) :
    (bodyCov hk hv).IsSymmetric := by
  intro v w
  rw [real_inner_comm _ v, bodyCov_inner, bodyCov_inner]
  simp only [mul_comm]

theorem bodyCov_map (hk : IsCompact K) (hv : 0 < volume K)
    (A : ℂ ≃ₗ[ℝ] ℂ) (b : ℂ)
    (hc : IsCompact ((fun z => A z + b) '' K)) (hp : 0 < volume ((fun z => A z + b) '' K)) :
    bodyCov hc hp = A.toLinearMap * bodyCov hk hv * LinearMap.adjoint A.toLinearMap := by
  apply LinearMap.ext
  intro v
  have hA : Continuous A := A.toContinuousLinearEquiv.continuous
  simp only [mul_apply_eq_comp]
  let S := (fun z => A z + b) '' K
  change (∫ z, inner ℝ (z - bodyMean S) v • (z - bodyMean S) ∂bodyLaw S) =
    A (∫ z, inner ℝ (z - bodyMean K) (LinearMap.adjoint A.toLinearMap v) •
      (z - bodyMean K) ∂bodyLaw K)
  unfold S
  rw [bodyMean_map hk hv A b, ← bodyLaw_map hk hv A b,
    integral_map (φ := fun z => A z + b) (f := fun z => inner ℝ (z - (A (bodyMean K) + b)) v • (z - (A (bodyMean K) + b))) (hA.add continuous_const).aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  refine Eq.trans ?_ (A.toContinuousLinearEquiv.integral_comp_comm (μ := bodyLaw K)
    (fun z => inner ℝ (z - bodyMean K) (LinearMap.adjoint A.toLinearMap v) • (z - bodyMean K)))
  apply integral_congr_ae
  apply ae_of_all
  intro z
  dsimp only
  rw [add_sub_add_right_eq_sub, ← map_sub, LinearMap.adjoint_inner_right, map_smul]
  rfl

#print axioms bodyCov_inner
#print axioms bodyCov_symmetric
#print axioms bodyCov_map
end Wigner.Walk
