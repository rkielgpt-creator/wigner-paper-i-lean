module
public import RotationAverage
public import HermiteAllModes

@[expose] public section

/-!
# The angularly averaged exterior quadrature form

Take the exterior probability of the rotated L² wave and integrate it
over an entire period. The result is exactly diagonal with the physical
Hermite tail weights. In particular it is coercive at each fixed scale.
-/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Set Topology

def exteriorMass (R : ℝ) (f : WaveSpace) : ℝ :=
  ∫ x : ℝ in {x : ℝ | R < |x|}, ‖f x‖^2

def quadratureTail {h : ℝ} (hh : 0 < h) (R : ℝ) (f : WaveSpace) : ℝ :=
  (2*π)⁻¹ * ∫ t in (0:ℝ)..2*π, exteriorMass R (oscillatorRotation hh t f)

theorem exteriorMass_restrict (R : ℝ) (f : WaveSpace) :
    exteriorMass R f =
      ‖LpToLpRestrictCLM ℝ ℂ ℂ volume 2 {x : ℝ | R < |x|} f‖^2 := by
  let S := {x : ℝ | R < |x|}
  let g := LpToLpRestrictCLM ℝ ℂ ℂ volume 2 S f
  have he : inner ℂ g g = (‖g‖ : ℂ)^2 := inner_self_eq_norm_sq_to_K g
  apply Complex.ofReal_injective
  rw [exteriorMass, ← integral_complex_ofReal, Complex.ofReal_pow, ← he, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [LpToLpRestrictCLM_coeFn ℂ S f] with x hx
  rw [show g x = f x from hx, RCLike.inner_apply, Complex.mul_conj', Complex.ofReal_pow]

theorem hermite_exterior {h : ℝ} (hh : 0 < h) (R : ℝ) (n : ℕ) :
    exteriorMass R (hermiteLp hh n) = hermiteTail h n R := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (hermite_memLp hh n).coeFn_toLp] with x hx
  rw [hermiteLp, hx]

theorem tail_le_one {h : ℝ} (hh : 0 < h) (n : ℕ) (R : ℝ) :
    hermiteTail h n R ≤ 1 := by
  apply le_trans _ (hermite_mass hh n).le
  exact setIntegral_le_integral (integrable_of_integral_eq_one (hermite_mass hh n))
    (Eventually.of_forall fun _ => sq_nonneg _)

theorem quadrature_diagonal {h : ℝ} (hh : 0 < h) (R : ℝ) (f : WaveSpace) :
    HasSum (fun n => ‖inner ℂ (hermiteLp hh n) f‖^2 * hermiteTail h n R)
      (quadratureTail hh R f) := by
  simp_rw [quadratureTail, ← hermite_exterior hh, exteriorMass_restrict]
  exact observation_average hh f _

theorem quadrature_upper {h : ℝ} (hh : 0 < h) (R : ℝ) (f : WaveSpace) :
    quadratureTail hh R f ≤ ‖f‖^2 := by
  exact hasSum_le (fun i => mul_le_of_le_one_right (sq_nonneg _) (tail_le_one hh i R))
    (quadrature_diagonal hh R f) (hermite_parseval hh f)

theorem quadrature_lower {h : ℝ} (hh : 0 < h) (R : ℝ) (f : WaveSpace) {d : ℝ}
    (hd : ∀ n, d ≤ hermiteTail h n R) :
    d * ‖f‖^2 ≤ quadratureTail hh R f := by
  rw [mul_comm]
  exact hasSum_le (fun i => mul_le_mul_of_nonneg_left (hd i) (sq_nonneg _))
    ((hermite_parseval hh f).mul_right d) (quadrature_diagonal hh R f)

theorem quadrature_coercive {R S : ℝ} (hr : 0 ≤ R) (hrs : R < S) :
    ∃ c : ℝ, 0 < c ∧ ∀ {h : ℝ} (hh : 0 < h) (f : WaveSpace),
      c * min h 1 * exp (-S^2/h) * ‖f‖^2 ≤ quadratureTail hh R f ∧
      quadratureTail hh R f ≤ ‖f‖^2 := by
  obtain ⟨c,hc,H⟩ := hermite_tail_global hr hrs
  exact ⟨c,hc,fun {h} hh f => ⟨quadrature_lower hh R f
    (fun n => (H h n hh).1.trans (H h n hh).2), quadrature_upper hh R f⟩⟩

#print axioms exteriorMass_restrict
#print axioms quadrature_diagonal
#print axioms quadrature_coercive
end Wigner.Fock
