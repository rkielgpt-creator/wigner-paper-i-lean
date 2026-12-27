module
public import WalkCovPositive
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-!
# Continuity of the covariance determinant and whitening

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 157-161 at da01ca20. In orthonormal coordinates the
whitening map is the inverse of the positive matrix square root.
-/

noncomputable section
namespace Wigner.Walk
open MeasureTheory Filter Topology
open scoped MatrixOrder Matrix.Norms.L2Operator

private abbrev planeMatrix :=
  (LinearMap.toMatrixOrthonormal Complex.orthonormalBasisOneI).toAlgEquiv

private lemma tendsto_planeMatrix {A : ℕ → Module.End ℝ ℂ} {B : Module.End ℝ ℂ}
    (h : ∀ v : ℂ, Tendsto (fun n => A n v) atTop (𝓝 (B v))) :
    Tendsto (fun n => planeMatrix (A n)) atTop (𝓝 (planeMatrix B)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  let b := Complex.orthonormalBasisOneI
  change Tendsto (fun n => LinearMap.toMatrixOrthonormal b (A n) i j) atTop
    (𝓝 (LinearMap.toMatrixOrthonormal b B i j))
  simp only [LinearMap.toMatrixOrthonormal_apply_apply]
  exact tendsto_const_nhds.inner (h (b j))

private lemma det_planeMatrix (B : Module.End ℝ ℂ) :
    (planeMatrix B).det = LinearMap.det B :=
  LinearMap.det_toMatrix Complex.orthonormalBasisOneI.toBasis B

theorem tendsto_covDet {K : Set ℂ} {S : ℕ → Set ℂ} (hk : IsCompact K)
    (hc : ∀ n, IsCompact (S n)) (hp : 0 < volume K) (hn : ∀ n, 0 < volume (S n))
    (hcov : ∀ v : ℂ, Tendsto (fun n => bodyCov (hc n) (hn n) v) atTop (𝓝 (bodyCov hk hp v))) :
    Tendsto (fun n => LinearMap.det (bodyCov (hc n) (hn n))) atTop
      (𝓝 (LinearMap.det (bodyCov hk hp))) := by
  simp_rw [← det_planeMatrix]
  exact (continuous_id.matrix_det.tendsto _).comp (tendsto_planeMatrix hcov)

private lemma whitening_root {K : Set ℂ} (hk : IsCompact K) (hi : (interior K).Nonempty)
    (hp : 0 < volume K) :
    0 ≤ planeMatrix (bodyCov hk hp) ∧
      CFC.sqrt (planeMatrix (bodyCov hk hp)) = planeMatrix (whitening hk hi).symm.toLinearMap := by
  obtain ⟨hpos, hs, _⟩ := whitening_spec hk hi hp
  have hroot : (planeMatrix (whitening hk hi).symm.toLinearMap).PosSemidef :=
    (LinearMap.posSemidef_toMatrix_iff Complex.orthonormalBasisOneI).mpr
      (LinearEquiv.isPositive_symm_iff.mpr hpos)
  rw [← hs, map_pow]
  exact ⟨Matrix.nonneg_iff_posSemidef.mpr (hroot.pow 2),
    CFC.sqrt_unique (sq _).symm (Matrix.nonneg_iff_posSemidef.mpr hroot)⟩

private lemma inv_symm_planeMatrix (L : ℂ ≃ₗ[ℝ] ℂ) :
    (planeMatrix L.symm.toLinearMap)⁻¹ = planeMatrix L.toLinearMap := by
  apply Matrix.inv_eq_right_inv
  rw [← map_mul, show L.symm.toLinearMap * L.toLinearMap = 1 by ext; simp, map_one]

theorem tendsto_whitening {K : Set ℂ} {S : ℕ → Set ℂ} (hk : IsCompact K)
    (hc : ∀ n, IsCompact (S n)) (hi : (interior K).Nonempty)
    (hj : ∀ n, (interior (S n)).Nonempty) (hp : 0 < volume K) (hn : ∀ n, 0 < volume (S n))
    (hcov : ∀ v : ℂ, Tendsto (fun n => bodyCov (hc n) (hn n) v) atTop (𝓝 (bodyCov hk hp v)))
    (v : ℂ) : Tendsto (fun n => whitening (hc n) (hj n) v) atTop (𝓝 (whitening hk hi v)) := by
  have hs : Tendsto (fun n => CFC.sqrt (planeMatrix (bodyCov (hc n) (hn n)))) atTop
      (𝓝 (CFC.sqrt (planeMatrix (bodyCov hk hp)))) := by
    apply (CFC.continuousOn_sqrt _ (whitening_root hk hi hp).1).tendsto.comp
    exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_planeMatrix hcov,
      Eventually.of_forall fun n => (whitening_root (hc n) (hj n) (hn n)).1⟩
  simp_rw [(whitening_root hk hi hp).2, fun n => (whitening_root (hc n) (hj n) (hn n)).2] at hs
  have hinv : ContinuousAt Inv.inv (planeMatrix (whitening hk hi).symm.toLinearMap) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv', det_planeMatrix]
    exact continuousAt_inv₀ (whitening hk hi).symm.isUnit_det'.ne_zero
  have hm := hinv.tendsto.comp hs
  simp only [Function.comp_def, inv_symm_planeMatrix] at hm
  let ev := (LinearMap.applyₗ (R := ℝ) (M₂ := ℂ) v).comp planeMatrix.symm.toLinearMap
  have he := (ev.continuous_of_finiteDimensional.tendsto _).comp hm
  have heval (A : Module.End ℝ ℂ) : ev (planeMatrix A) = A v := by
    change planeMatrix.symm (planeMatrix A) v = _
    rw [AlgEquiv.symm_apply_apply]
  simpa only [Function.comp_def, heval, LinearEquiv.coe_toLinearMap] using he

#print axioms tendsto_covDet
#print axioms tendsto_whitening
end Wigner.Walk
