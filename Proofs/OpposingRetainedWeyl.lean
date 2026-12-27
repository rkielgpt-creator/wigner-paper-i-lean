module
public import OpposingRetainedPolar

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingTemporal.Stationary.Low
open scoped ENNReal ComplexConjugate

def retainedWeylEntry (b : ℝ) (ξ : ℂ) (t : ℝ) (M : ℝ × ℝ → ℂ)
    (h g : TubeAngularL2) (v f : ℝ → ℂ) (p : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℂ :=
  M (‖tubeCartesian p.1‖^2,‖tubeCartesian p.2‖^2) *
    (conj (sphericalLift h v (tubeCartesian p.1)) *
      ShearSchur.tensor 4 (Shear.kernel b ξ t) p.1 p.2 *
      sphericalLift g f (tubeCartesian p.2))

theorem retained_weyl_integrable {b t : ℝ} {ξ : ℂ} (hb : 0 < b) (hξ : 0 < ξ.re)
    {M : ℝ × ℝ → ℂ} (hM : Measurable M) {B : ℝ} (hB : ∀ p, ‖M p‖ ≤ B)
    (h g : TubeAngularL2) {v f : ℝ → ℂ} (hvm : Measurable v) (hfm : Measurable f)
    (hv : MemLp v 2) (hf : MemLp f 2) :
    Integrable (retainedWeylEntry b ξ t M h g v f) (volume.prod volume) := by
  let T := tubeCartesian
  have hT := tubeCartesian_measurePreserving
  have hJ := (Shear.kernel_datum hb hξ t).joint
    ((sphericalLift_mem g hfm hf).comp_measurePreserving hT)
    ((sphericalLift_mem h hvm hv).comp_measurePreserving hT)
    ((sphericalLift_measurable g hfm).comp hT.measurable)
    ((sphericalLift_measurable h hvm).comp hT.measurable)
  let P (p : (Fin 4 → ℝ) × (Fin 4 → ℝ)) := (‖T p.1‖^2,‖T p.2‖^2)
  have hp : Measurable P := by
    have htm : Measurable T := hT.measurable
    unfold P
    fun_prop
  exact hJ.bdd_mul (hM.comp hp).aestronglyMeasurable (ae_of_all _ (fun p => hB (P p)))

theorem retained_position_norm (r : RetainedRadius) (x : TubeSphere) :
    ‖tubeCartesian (retainedPosition (r,x))‖ = (r:ℝ) := by
  rw [retained_position_cartesian,norm_smul,Real.norm_eq_abs,abs_of_pos (mem_Ioi.mp r.property),
    mem_sphere_zero_iff_norm.mp x.property,mul_one]

def retainedWeylRadius (b : ℝ) (ξ : ℂ) (t : ℝ) (M : ℝ × ℝ → ℂ)
    (ℓ : ℕ) (h g : TubeAngularL2) (v f : ℝ → ℂ) (r s : ℝ) : ℂ :=
  (2*(Real.pi:ℂ)^2)^2 *
  (M (r^2,s^2) * (conj (radialValue v r) *
    (((4*(Real.pi:ℂ)*(b:ℂ)*ξ)^2)⁻¹ *
      Complex.exp (-coeffA b ξ t*((r^2:ℝ):ℂ) - coeffB b ξ t*((s^2:ℝ):ℂ))) * radialValue f s)) *
    (angularExponentialEigenvalue ℓ (coeffC b ξ t*(r:ℂ)*(s:ℂ)) * inner ℂ h (angularZonalProj ℓ g))

theorem retained_weyl_radius (b : ℝ) (ξ : ℂ) (t : ℝ) (M : ℝ × ℝ → ℂ)
    (ℓ : ℕ) (h g : TubeAngularL2) (v f : ℝ → ℂ) (r s : RetainedRadius) :
    (∫ x, ∫ y, retainedWeylEntry b ξ t M h (angularZonalProj ℓ g) v f
      (retainedPosition (r,x),retainedPosition (s,y)) ∂tubeSphereArea ∂tubeSphereArea) =
      retainedWeylRadius b ξ t M ℓ h g v f r s := by
  let w := coeffC b ξ t*(r.val:ℂ)*(s.val:ℂ)
  let D := M (r.val^2,s.val^2) * (conj (radialValue v r) *
    (((4*(Real.pi:ℂ)*(b:ℂ)*ξ)^2)⁻¹ *
      Complex.exp (-coeffA b ξ t*((r.val^2:ℝ):ℂ) - coeffB b ξ t*((s.val^2:ℝ):ℂ))) *
      radialValue f s)
  have hentry (x y : TubeSphere) :
      retainedWeylEntry b ξ t M h (angularZonalProj ℓ g) v f
        (retainedPosition (r,x),retainedPosition (s,y)) =
      D * (conj (h x) * Complex.exp (w*(inner ℝ (x:TubeE4) (y:TubeE4):ℂ)) *
        angularZonalProj ℓ g y) := by
    simp only [retainedWeylEntry,retained_position_lift,retained_cartesian_tensor,
      retained_position_norm,map_mul]
    simp only [retained_position_cartesian,real_inner_smul_left,
      real_inner_smul_right,Complex.ofReal_mul]
    rw [Complex.exp_add,show coeffC b ξ t * (↑s.val * (↑r.val *
      ↑(inner ℝ (x:TubeE4) (y:TubeE4)))) = w*↑(inner ℝ (x:TubeE4) (y:TubeE4)) by unfold w;ring]
    unfold D
    ring
  simp_rw [hentry,integral_const_mul,sphere_area_probability_measure,integral_smul_measure,
    ENNReal.toReal_ofReal (show 0 ≤ 2*Real.pi^2 by positivity),integral_smul,
    retained_spherical_pair,Complex.real_smul]
  change _ = (2*(Real.pi:ℂ)^2)^2 * D * (angularExponentialEigenvalue ℓ w *
    inner ℂ h (angularZonalProj ℓ g))
  push_cast
  ring

#print axioms retained_weyl_integrable
#print axioms retained_position_norm
#print axioms retained_weyl_radius
end Wigner.Opposing.Tube
