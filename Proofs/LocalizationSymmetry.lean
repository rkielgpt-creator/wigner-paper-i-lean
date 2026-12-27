module
public import WeakAssembly

@[expose] public section

/-! The operator defined by the actual compact-set Wigner integral is self-adjoint. -/
noncomputable section
namespace Wigner.Strip.Interior
open MeasureTheory Wigner.Fock
open scoped ComplexConjugate

theorem localization_selfAdjoint {K : Set ℂ} (hk : IsCompact K) {h : ℝ} (hh : 0 < h) :
    IsSelfAdjoint (localization hh hk) := by
  change ContinuousLinearMap.adjoint (localization hh hk) = _
  ext f : 1
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, localization_inner,
    localization_inner, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with z
  rw [wignerLp_inner, wignerLp_inner, map_mul, map_inv₀, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, inner_conj_symm]
  let P := parityIsometry h z.re z.im
  have he : inner ℂ g (P f) = inner ℂ (P g) f := by
    rw [← P.inner_map_map g (P f), show P (P f) = f from parity_involutive h z.re z.im f]
  rw [show inner ℂ g (parityIsometry h z.re z.im f) = _ from he]

#print axioms localization_selfAdjoint
end Wigner.Strip.Interior
