module
public import OvalFlatTransfer

@[expose] public section

/-! Positivity of the physical Wigner form on a pair of waves.
The restriction set can be unbounded. Only the four entries for this
pair are assumed integrable on the plane. -/
noncomputable section
namespace Wigner.Oval

open MeasureTheory Wigner.Fock
open scoped ComplexConjugate

variable {f g : WaveSpace}

/-- Pointwise superposition follows from the modulated parity formula. -/
theorem flat_wigner_pair_expand (f g : WaveSpace) (t z : ℂ) :
    wignerLp 1 (f + t • g) (f + t • g) z =
      (wignerLp 1 f f z + conj t * wignerLp 1 f g z) +
      (t * wignerLp 1 g f z + t * conj t * wignerLp 1 g g z) := by
  simp only [wignerLp_inner, map_add, map_smul, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right]
  ring

theorem integrable_flat_wigner_pair (hff : Integrable (wignerLp 1 f f))
    (hfg : Integrable (wignerLp 1 f g)) (hgf : Integrable (wignerLp 1 g f))
    (hgg : Integrable (wignerLp 1 g g)) (t : ℂ) :
    Integrable (wignerLp 1 (f + t • g) (f + t • g)) := by
  rw [funext (flat_wigner_pair_expand f g t)]
  exact (hff.add (hfg.const_mul (conj t))).add
    ((hgf.const_mul t).add (hgg.const_mul (t * conj t)))

theorem flat_wigner_pair_integral (S : Set ℂ) (hff : Integrable (wignerLp 1 f f))
    (hfg : Integrable (wignerLp 1 f g)) (hgf : Integrable (wignerLp 1 g f))
    (hgg : Integrable (wignerLp 1 g g)) (t : ℂ) :
    (∫ z in S, wignerLp 1 (f + t • g) (f + t • g) z) =
      ((∫ z in S, wignerLp 1 f f z) + conj t * (∫ z in S, wignerLp 1 f g z)) +
      (t * conj (∫ z in S, wignerLp 1 f g z) + t * conj t * (∫ z in S, wignerLp 1 g g z)) := by
  have hL : IntegrableOn (fun z => wignerLp 1 f f z + conj t * wignerLp 1 f g z) S :=
    (hff.add (hfg.const_mul (conj t))).integrableOn
  have hR : IntegrableOn (fun z => t * wignerLp 1 g f z + t * conj t * wignerLp 1 g g z) S :=
    ((hgf.const_mul t).add (hgg.const_mul (t * conj t))).integrableOn
  simp_rw [flat_wigner_pair_expand]
  rw [integral_add hL hR, integral_add hff.integrableOn (hfg.const_mul (conj t)).integrableOn,
    integral_add (hgf.const_mul t).integrableOn (hgg.const_mul (t * conj t)).integrableOn,
    integral_const_mul, integral_const_mul, integral_const_mul]
  simp_rw [wignerLp_swap 1 f g, integral_conj]

/-- Take the complex coefficient along the direction of the off-diagonal entry.
The discriminant test includes the case of a vanishing diagonal entry. -/
private theorem flat_pair_discriminant {A B D : ℂ} (hA : 0 ≤ A.re) (hD : 0 ≤ D.re)
    (h : ∀ t : ℂ, 0 ≤ ((A + conj t * B) + (t * conj B + t * conj t * D)).re) :
    ‖B‖^2 ≤ A.re * D.re := by
  by_cases hB : B = 0
  · simpa [hB] using mul_nonneg hA hD
  have hq : ∀ x : ℝ, 0 ≤ (‖B‖^2 * D.re) * (x * x) + (2 * ‖B‖^2) * x + A.re := by
    intro x
    apply (h ((x : ℂ) * B)).trans_eq
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  apply le_of_mul_le_mul_left _ (pow_pos (norm_pos_iff.mpr hB) 2)
  nlinarith only [hd]

/-- Nonnegativity on integrable diagonal Wigner tests forces the exact
two-wave determinant bound on any restriction set. -/
theorem flat_wigner_pair_psd {S : Set ℂ}
    (hpos : ∀ u : WaveSpace, Integrable (wignerLp 1 u u) →
      0 ≤ (∫ z in S, wignerLp 1 u u z).re)
    {f g : WaveSpace} (hff : Integrable (wignerLp 1 f f)) (hfg : Integrable (wignerLp 1 f g))
    (hgf : Integrable (wignerLp 1 g f)) (hgg : Integrable (wignerLp 1 g g)) :
    ‖∫ z in S, wignerLp 1 f g z‖^2 ≤
      (∫ z in S, wignerLp 1 f f z).re * (∫ z in S, wignerLp 1 g g z).re := by
  apply flat_pair_discriminant (hpos f hff) (hpos g hgg)
  intro t
  rw [← flat_wigner_pair_integral S hff hfg hgf hgg t]
  exact hpos _ (integrable_flat_wigner_pair hff hfg hgf hgg t)

#print axioms flat_wigner_pair_expand
#print axioms integrable_flat_wigner_pair
#print axioms flat_wigner_pair_integral
#print axioms flat_wigner_pair_psd

end Wigner.Oval
