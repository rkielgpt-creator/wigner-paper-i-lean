module
public import GeneralMarginal
public import WignerDecay

@[expose] public section

/-! The Cartesian chart aligned with a given direction and its a.e. marginal. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Set Topology
open scoped ComplexConjugate SchwartzMap

def planeRotation (t : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := circleMap 0 1 t * z
  invFun z := conj (circleMap 0 1 t) * z
  left_inv z := by dsimp only; rw [← mul_assoc, Complex.conj_mul']; simp
  right_inv z := by dsimp only; rw [← mul_assoc, Complex.mul_conj']; simp
  map_add' _ _ := mul_add _ _ _
  map_smul' r z := by simp only [RingHom.id_apply, Complex.real_smul]; ring
  norm_map' z := by simp

def planeChart (t : ℝ) : ℝ × ℝ ≃ᵐ ℂ :=
  Complex.measurableEquivRealProd.symm.trans (planeRotation t).toHomeomorph.toMeasurableEquiv

theorem planeChart_apply (t : ℝ) (qp : ℝ × ℝ) : planeChart t qp = ray t qp.1 qp.2 := by
  change circleMap 0 1 t * Complex.equivRealProd.symm qp = _
  rw [Complex.equivRealProd_symm_apply]
  rfl

theorem planeChart_mp (t : ℝ) : MeasurePreserving (planeChart t) volume volume :=
  (planeRotation t).measurePreserving.comp
    (Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd)

def lineProjection (t : ℝ) (z : ℂ) : ℝ := z.re * cos t + z.im * sin t

theorem lineProjection_ray (t q p : ℝ) : lineProjection t (ray t q p) = q := by
  have h : ∀ z : ℂ, lineProjection t z = (conj (circleMap 0 1 t) * z).re := by
    intro z
    simp [lineProjection, circleMap_zero, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  rw [h, ray, ←mul_assoc, Complex.conj_mul']
  simp [coordinate]

def rotatedWave {h : ℝ} (hh : 0 < h) (t : ℝ) (f : 𝓢(ℝ, ℂ)) : WaveSpace :=
  oscillatorRotation hh t (f.toLp 2)

theorem rotated_marginal {h : ℝ} (hh : 0 < h) (t : ℝ) (f g : 𝓢(ℝ, ℂ)) :
    (fun q => ∫ p, wignerLp h (f.toLp 2) (g.toLp 2) (ray t q p)) =ᵐ[volume]
    fun q => rotatedWave hh t f q * conj (rotatedWave hh t g q) := by
  have hi := wigner_ray_integrable hh f g t
  simp_rw [wignerLp_ray hh] at hi ⊢
  exact wignerLp_marginal_ae hh _ _ hi

#print axioms planeChart_mp
#print axioms lineProjection_ray
#print axioms rotated_marginal
end Wigner.Fock
