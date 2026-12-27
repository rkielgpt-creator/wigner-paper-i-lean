module
public import UnboundedGeometry

@[expose] public section

/-!
# Normal forms of the unbounded regions in Theorem 3.1

We use rotations and allow changes on null sets. Open intervals suffice
for the cylinders. In particular a closed affine half-plane becomes
a cylinder after rotation and deletion of its boundary.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Set MeasureTheory Wigner.Fock Filter

variable {K : Set ℂ}

def unboundedNormalForm (K : Set ℂ) : Prop :=
  ∃ θ : ℝ, (∃ J : Set ℝ, IsOpen J ∧ J.Nonempty ∧ Convex ℝ J ∧
    planeRotation θ ⁻¹' K =ᵐ[volume] Complex.re ⁻¹' J) ∨
    (∃ a b c : ℝ, 0 < a ∧
      planeRotation θ ⁻¹' K =ᵐ[volume] {z : ℂ | a*z.re^2+b*z.re+c ≤ z.im})

private theorem affine_cylinder (b c : ℝ) :
    ∃ φ t : ℝ, planeRotation φ ⁻¹' {z : ℂ | b*z.re+c ≤ z.im} =ᵐ[volume]
      Complex.re ⁻¹' Ioi t := by
  let w := Complex.mk (-b) 1
  have hw : w ≠ 0 := fun h => one_ne_zero (congrArg Complex.im h)
  have hn := norm_pos_iff.mpr hw
  let u := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := by
    rw [show u = ‖w‖⁻¹ • w from rfl,norm_smul, Real.norm_of_nonneg (inv_pos.mpr hn).le,
      inv_mul_cancel₀ hn.ne']
  have he (z : ℂ) : planeRotation u.arg z = u*z := by
    change circleMap 0 1 u.arg * z = _
    rw [← hu,circleMap_zero_norm_arg]
  let r := ‖w‖⁻¹ * (1+b^2)
  have hr : 0 < r := by unfold r; positivity
  have heq (z : ℂ) : (planeRotation u.arg z).im - b*(planeRotation u.arg z).re = r*z.re := by
    rw [he]
    simp only [r,u,Complex.real_smul,Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_im,Complex.mul_re,zero_mul,add_zero,sub_zero]
    change ‖w‖⁻¹ * (-b)*z.im + ‖w‖⁻¹*1*z.re - b*(‖w‖⁻¹ * (-b)*z.re - ‖w‖⁻¹*1*z.im) = _
    ring
  refine ⟨u.arg,c/r,?_⟩
  have hs : planeRotation u.arg ⁻¹' {z : ℂ | b*z.re+c ≤ z.im} = Complex.re ⁻¹' Ici (c/r) := by
    ext z
    change b*(planeRotation u.arg z).re+c ≤ (planeRotation u.arg z).im ↔ c/r ≤ z.re
    rw [div_le_iff₀ hr,mul_comm z.re,← heq]
    constructor <;> intro h <;> linarith
  rw [hs,← closure_Ioi,Complex.isOpenMap_re.preimage_closure_eq_closure_preimage
    Complex.continuous_re]
  have hcv : Convex ℝ (Complex.re ⁻¹' Ioi (c/r)) :=
    (convex_Ioi _).linear_preimage Complex.reCLM.toLinearMap
  exact closure_ae_eq_of_null_frontier (hcv.addHaar_frontier volume)

theorem affine_unboundedNormalForm {θ : ℝ} (b c : ℝ)
    (h : planeRotation θ ⁻¹' K =ᵐ[volume] {z : ℂ | b*z.re+c ≤ z.im}) :
    unboundedNormalForm K := by
  obtain ⟨φ,t,he⟩ := affine_cylinder b c
  refine ⟨θ+φ,Or.inl ⟨Ioi t,isOpen_Ioi,nonempty_Ioi,convex_Ioi _,?_⟩⟩
  have hrot : planeRotation (θ+φ) ⁻¹' K = planeRotation φ ⁻¹' (planeRotation θ ⁻¹' K) := by
    ext z
    change circleMap 0 1 (θ+φ) * z ∈ K ↔ circleMap 0 1 θ * (circleMap 0 1 φ * z) ∈ K
    rw [← mul_assoc,circleMap_zero_mul,mul_one]
  rw [hrot]
  exact ((planeRotation φ).measurePreserving.quasiMeasurePreserving.preimage_ae_eq h).trans he

#print axioms affine_unboundedNormalForm
end Wigner.NegativeCorrection
