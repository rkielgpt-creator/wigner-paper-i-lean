module
public import WignerMoments

@[expose] public section

/-!
# Plancherel in the momentum coordinate

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's setup.tex 13-18 at d453a6b7, for the estimate in walk.tex 52-56.
We use Account 5's Schwartz slices, Wigner marginal and parity bound.
-/

noncomputable section
namespace Wigner.Walk

open Wigner.Fock Real MeasureTheory FourierTransform
open scoped ComplexConjugate SchwartzMap

/-- With the correlation evaluated at `q ± y`, the Fourier rescaling leaves
one factor of `1 / (π h)` in the momentum integral. -/
theorem moyal_slice {h : ℝ} (hh : 0 < h) (f g u v : 𝓢(ℝ, ℂ)) (q : ℝ) :
    (∫ p : ℝ, wigner h f g q p * conj (wigner h u v q p)) =
      ((π*h:ℝ):ℂ)⁻¹ * ∫ y : ℝ, correlation f g q y * conj (correlation u v q y) := by
  let a := π * h
  have ha : 0 < a := mul_pos pi_pos hh
  let S := schwartzSlice f g q
  let T := schwartzSlice u v q
  let F := fun p : ℝ => 𝓕 S p * conj (𝓕 T p)
  have hF : (∫ p : ℝ, F p) = ∫ y : ℝ, correlation f g q y * conj (correlation u v q y) := by
    simpa only [RCLike.inner_apply, F, S, T, schwartzSlice_eq] using
      SchwartzMap.integral_inner_fourier_fourier T S
  have he (p : ℝ) : wigner h f g q p * conj (wigner h u v q p) =
      ((a : ℂ)⁻¹ * (a : ℂ)⁻¹) * F (p / a) := by
    unfold F S T a
    rw [wigner_slice hh, wigner_slice hh, map_mul, map_inv₀, Complex.conj_ofReal]
    ring
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_div F a, abs_of_pos ha, Complex.real_smul,
    hF, mul_assoc, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr ha.ne')]

/-- An integrable Schwartz Wigner function times a bounded conjugate
Wigner function is integrable on the plane. -/
theorem moyal_integrable {h : ℝ} (hh : 0 < h) (f g u v : 𝓢(ℝ, ℂ)) :
    Integrable (fun z : ℂ => wigner h f g z.re z.im * conj (wigner h u v z.re z.im)) := by
  refine (wigner_plane_integrable hh f g).mul_bdd
    (c := (π*h)⁻¹ * ‖u.toLp 2 (volume : Measure ℝ)‖ * ‖v.toLp 2 (volume : Measure ℝ)‖)
    (Complex.continuous_conj.comp_aestronglyMeasurable
      (wigner_plane_integrable hh u v).aestronglyMeasurable) ?_
  filter_upwards with z
  rw [RCLike.norm_conj, ← wignerLp_schwartz]
  exact wignerLp_bound hh _ _ z

#print axioms moyal_slice
#print axioms moyal_integrable
end Wigner.Walk
