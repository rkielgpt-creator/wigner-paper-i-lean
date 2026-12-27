module
public import UnboundedNormalForm
public import Mathlib.Analysis.Complex.Isometry

@[expose] public section

/-! Any invertible real affine change of variables in either positive
model still has the stated normal form. Align the second coordinate
with the inverse image of the vertical direction. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Set MeasureTheory Wigner.Fock Filter

private theorem vertical_coordinates (A : ℂ ≃ₗ[ℝ] ℂ) :
    ∃ θ x y d : ℝ, x ≠ 0 ∧ 0 < d ∧ ∀ z,
      (A (planeRotation θ z)).re = x*z.re ∧
      (A (planeRotation θ z)).im = y*z.re + d*z.im := by
  let w := A.symm Complex.I
  have hw : w ≠ 0 := by
    intro h
    have h' : A (A.symm Complex.I) = A 0 := congrArg A h
    rw [A.apply_symm_apply,map_zero] at h'
    exact Complex.I_ne_zero h'
  have hn := norm_pos_iff.mpr hw
  let u := (‖w‖⁻¹ • w) * (-Complex.I)
  let θ := u.arg
  let d := ‖w‖⁻¹
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_mul,norm_neg,Complex.norm_I,mul_one,norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hn).le,inv_mul_cancel₀ hn.ne']
  have hr : planeRotation θ Complex.I = d • w := by
    change circleMap 0 1 u.arg * Complex.I = _
    rw [← hu,circleMap_zero_norm_arg]
    simp [u,d,mul_assoc]
  have hA : A (planeRotation θ Complex.I) = d • Complex.I := by
    rw [hr,map_smul]
    simp [w]
  let p := A (planeRotation θ 1)
  have h (z : ℂ) : A (planeRotation θ z) = z.re • p + z.im • (d • Complex.I) := by
    have hz : z.re • (1 : ℂ) + z.im • Complex.I = z := by simp [Complex.real_smul]
    have ht := congrArg (fun q => A (planeRotation θ q)) hz
    simp only [map_add,map_smul,hA] at ht
    exact ht.symm
  have H (z : ℂ) : (A (planeRotation θ z)).re = p.re*z.re ∧
      (A (planeRotation θ z)).im = p.im*z.re + d*z.im := by
    rw [h]
    simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,
      Complex.I_re,Complex.I_im,mul_one,mul_zero,add_zero]
    constructor <;> ring
  refine ⟨θ,p.re,p.im,d,?_,inv_pos.mpr hn,H⟩
  intro hp
  have h1 := (H ((planeRotation θ).symm (A.symm 1))).1
  simp [hp] at h1

variable {K : Set ℂ}

theorem cylinder_affine_normalForm (A : ℂ ≃ₗ[ℝ] ℂ) (w : ℂ)
    {J : Set ℝ} (hn : (interior J).Nonempty) (hc : Convex ℝ J)
    (he : K =ᵐ[volume] {z : ℂ | (A z + w).re ∈ J}) : unboundedNormalForm K := by
  obtain ⟨θ,x,y,d,hx,_,h⟩ := vertical_coordinates A
  let D := (fun r : ℝ => x*r + w.re) ⁻¹' J
  obtain ⟨r,hr⟩ := hn
  have hne : (interior D).Nonempty := by
    refine ⟨(r-w.re)/x,preimage_interior_subset_interior_preimage (t := J)
      (show Continuous (fun u : ℝ => x*u+w.re) by fun_prop) ?_⟩
    change x*((r-w.re)/x)+w.re ∈ interior J
    rwa [mul_div_cancel₀ _ hx,sub_add_cancel]
  have hcv : Convex ℝ D := by
    intro a ha b hb s t hs ht hst
    change x*(s*a+t*b)+w.re ∈ J
    rw [show x*(s*a+t*b)+w.re = s*(x*a+w.re)+t*(x*b+w.re) by
      linarith only [congrArg (fun u : ℝ => w.re*u) hst]]
    exact hc (show x*a+w.re ∈ J from ha) (show x*b+w.re ∈ J from hb) hs ht hst
  have hplane : Convex ℝ (Complex.re ⁻¹' D) := hcv.linear_preimage Complex.reCLM.toLinearMap
  refine ⟨θ,Or.inl ⟨interior D,isOpen_interior,hne,hcv.interior,?_⟩⟩
  rw [Complex.isOpenMap_re.preimage_interior_eq_interior_preimage Complex.continuous_re]
  refine ((planeRotation θ).measurePreserving.quasiMeasurePreserving.preimage_ae_eq he).trans ?_
  refine EventuallyEqSet.trans ?_ (interior_ae_eq_of_null_frontier (hplane.addHaar_frontier volume)).symm
  apply EventuallyEqSet.of_eq
  ext z
  change (A (planeRotation θ z) + w).re ∈ J ↔ x*z.re + w.re ∈ J
  rw [Complex.add_re,(h z).1]

theorem parabola_affine_normalForm (A : ℂ ≃ₗ[ℝ] ℂ) (w : ℂ)
    {a : ℝ} (ha : 0 < a) (b c : ℝ)
    (he : K =ᵐ[volume] {z : ℂ | a*(A z + w).re^2+b*(A z + w).re+c ≤ (A z + w).im}) :
    unboundedNormalForm K := by
  obtain ⟨θ,x,y,d,hx,hd,h⟩ := vertical_coordinates A
  let A' := a*x^2/d
  let B' := (2*a*x*w.re+b*x-y)/d
  let C' := (a*w.re^2+b*w.re+c-w.im)/d
  have hp : 0 < A' := div_pos (mul_pos ha (sq_pos_of_ne_zero hx)) hd
  refine ⟨θ,Or.inr ⟨A',B',C',hp,?_⟩⟩
  refine ((planeRotation θ).measurePreserving.quasiMeasurePreserving.preimage_ae_eq he).trans ?_
  apply EventuallyEqSet.of_eq
  ext z
  change (a*(A (planeRotation θ z)+w).re^2+b*(A (planeRotation θ z)+w).re+c ≤
    (A (planeRotation θ z)+w).im) ↔ A'*z.re^2+B'*z.re+C' ≤ z.im
  rw [Complex.add_re,Complex.add_im,(h z).1,(h z).2]
  have hcoef : A'*z.re^2+B'*z.re+C' =
      (a*(x*z.re+w.re)^2+b*(x*z.re+w.re)+c-y*z.re-w.im)/d := by
    unfold A' B' C'
    field_simp
    ring
  rw [hcoef,div_le_iff₀ hd]
  constructor <;> intro hh <;> linarith

set_option maxHeartbeats 650000 in
/-- In the plane an affine map with linear determinant one is symplectic.
The two conditions use arbitrary interval endpoints and allow arbitrary
changes on null sets. -/
theorem unboundedNormalForm_iff_symplectic :
    unboundedNormalForm K ↔ ∃ (A : ℂ ≃ₗ[ℝ] ℂ) (w : ℂ), LinearMap.det A.toLinearMap = 1 ∧
      ((∃ J : Set ℝ, (interior J).Nonempty ∧ Convex ℝ J ∧
        K =ᵐ[volume] {z : ℂ | (A z + w).re ∈ J}) ∨
       (∃ a b c : ℝ, 0 < a ∧ K =ᵐ[volume]
         {z : ℂ | a*(A z+w).re^2 + b*(A z+w).re + c ≤ (A z+w).im})) := by
  constructor
  · rintro ⟨θ,h⟩
    let A := (planeRotation (-θ)).toLinearEquiv
    have hd : LinearMap.det A.toLinearMap = 1 := by
      let u : Circle := ⟨circleMap 0 1 (-θ),by simp [Submonoid.unitSphere]⟩
      have hu : planeRotation (-θ) = _root_.rotation u := by
        apply LinearIsometryEquiv.ext
        intro z
        rfl
      unfold A
      rw [hu]
      exact _root_.det_rotation u
    have rot (S : Set ℂ) (he : planeRotation θ ⁻¹' K =ᵐ[volume] S) :
        K =ᵐ[volume] A ⁻¹' S := by
      have hi := (planeRotation (-θ)).measurePreserving.quasiMeasurePreserving.preimage_ae_eq he
      have hcancel : planeRotation (-θ) ⁻¹' (planeRotation θ ⁻¹' K) = K := by
        ext z
        change circleMap 0 1 θ * (circleMap 0 1 (-θ) * z) ∈ K ↔ z ∈ K
        rw [← mul_assoc,circleMap_zero_mul]
        simp [circleMap]
      rw [hcancel] at hi
      exact hi
    refine ⟨A,0,hd,?_⟩
    rcases h with ⟨J,ho,hn,hc,he⟩ | ⟨a,b,c,ha,he⟩
    · refine Or.inl ⟨J,by rwa [ho.interior_eq],hc,?_⟩
      simp only [add_zero]
      exact rot (Complex.re ⁻¹' J) he
    · refine Or.inr ⟨a,b,c,ha,?_⟩
      simp only [add_zero]
      exact rot {z : ℂ | a*z.re^2 + b*z.re + c ≤ z.im} he
  · rintro ⟨A,w,_,h⟩
    rcases h with ⟨J,hn,hc,he⟩ | ⟨a,b,c,ha,he⟩
    · exact cylinder_affine_normalForm A w hn hc he
    · exact parabola_affine_normalForm A w ha b c he

#print axioms unboundedNormalForm_iff_symplectic
#print axioms cylinder_affine_normalForm
#print axioms parabola_affine_normalForm
end Wigner.NegativeCorrection
