module
public import PlanarWignerBound
public import WeylHermite
public import WeakAssembly

@[expose] public section

/-!
# The Weyl operator for a square-integrable symbol

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's setup.tex 13-18 at 51e85f4e. We use Account 5's Wigner integral
and the sesquilinear form construction from WeakAssembly.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Fock MeasureTheory Real InnerProductSpace
open scoped ComplexConjugate

variable {h : ℝ} (hh : 0 < h) (a : Lp ℂ 2 (volume : Measure ℂ))

include hh in
theorem weyl_integrable (f g : WaveSpace) :
    Integrable (fun z : ℂ => a z * wignerLp h f g z) := by
  obtain ⟨hm, _⟩ := wigner_mem_bound hh f g
  exact (Lp.memLp a).integrable_mul hm

include hh in
theorem weyl_bound (f g : WaveSpace) :
    ‖∫ z, a z * wignerLp h f g z‖ ≤ (√((2*π*h)⁻¹) * ‖a‖) * ‖g‖ * ‖f‖ := by
  obtain ⟨hm, hb⟩ := wigner_mem_bound hh f g
  have he : inner ℂ (star a) (hm.toLp _) = ∫ z, a z * wignerLp h f g z := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_star a, hm.coeFn_toLp] with z hz hw
    rw [hw, hz, RCLike.inner_apply]
    simp [mul_comm]
  rw [← he]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [symbolStar_norm]
  exact (mul_le_mul_of_nonneg_left hb (norm_nonneg a)).trans_eq (by ring)

def weylForm : WaveSpace →ₗ⋆[ℂ] WaveSpace →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun g f => ∫ z, a z * wignerLp h f g z)
    (by
      intro g k f
      rw [← integral_add (weyl_integrable hh a f g) (weyl_integrable hh a f k)]
      simp only [wignerLp_inner, map_add, inner_add_left, mul_add])
    (by
      intro c g f
      rw [smul_eq_mul, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      rw [wignerLp_inner, wignerLp_inner, map_smul, inner_smul_left]
      ring)
    (by
      intro g f k
      rw [← integral_add (weyl_integrable hh a f g) (weyl_integrable hh a k g)]
      simp only [wignerLp_inner, inner_add_right, mul_add])
    (by
      intro c g f
      rw [smul_eq_mul, RingHom.id_apply, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      rw [wignerLp_inner, wignerLp_inner, inner_smul_right]
      ring)

/-- Weyl quantization on the physical wave space, defined by the bounded Wigner pairing. -/
def weylOp : WaveSpace →L[ℂ] WaveSpace :=
  ContinuousLinearMap.adjoint (continuousLinearMapOfBilin
    ((weylForm hh a).mkContinuous₂ (√((2*π*h)⁻¹) * ‖a‖)
      (fun g f => weyl_bound hh a f g)))

theorem weylOp_inner (f g : WaveSpace) :
    inner ℂ g (weylOp hh a f) = ∫ z, a z * wignerLp h f g z := by
  rw [weylOp, ContinuousLinearMap.adjoint_inner_right, continuousLinearMapOfBilin_apply]
  rfl

#print axioms weyl_integrable
#print axioms weylOp_inner
end Wigner.Walk
