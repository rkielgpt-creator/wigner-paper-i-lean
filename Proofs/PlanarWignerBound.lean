module
public import WeylDefs
public import WalkMean

@[expose] public section

/-!
# The cross Wigner transform of two L² waves

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's setup.tex 13-18 at 51e85f4e, using Account 5's WaveSpace,
Schwartz density and uniform Wigner convergence.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Fock Wigner.Strip.Interior MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap ENNReal

private theorem wigner_eLpNorm_schwartz {h : ℝ} (hh : 0 < h) (f g : 𝓢(ℝ, ℂ)) :
    eLpNorm (wignerLp h (f.toLp 2) (g.toLp 2)) 2 volume =
      ENNReal.ofReal (√((2*π*h)⁻¹) * ‖f.toLp 2 (volume : Measure ℝ)‖ *
        ‖g.toLp 2 (volume : Measure ℝ)‖) := by
  have hm : MemLp (wignerLp h (f.toLp 2) (g.toLp 2)) 2 volume := by
    rw [funext (wignerLp_schwartz h f g)]
    apply (memLp_two_iff_integrable_sq_norm
      (wigner_plane_integrable hh f g).aestronglyMeasurable).mpr
    simpa only [norm_mul, RCLike.norm_conj, sq] using (moyal_integrable hh f g f g).norm
  have hi : inner ℂ (hm.toLp _) (hm.toLp _) =
      (((2*π*h)⁻¹ : ℝ) : ℂ) *
        inner ℂ (f.toLp 2 (volume : Measure ℝ)) (f.toLp 2) *
        inner ℂ (g.toLp 2 (volume : Measure ℝ)) (g.toLp 2) := by
    rw [← moyal_schwartz hh, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with z hz
    rw [hz, wignerLp_schwartz, RCLike.inner_apply]
  rw [← Lp.eNorm_toLp hm, ← ofReal_norm]
  apply congrArg ENNReal.ofReal
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  apply Complex.ofReal_injective
  simp only [inner_self_eq_norm_sq_to_K] at hi
  rw [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_pow]
  exact hi

private theorem wigner_meas {h : ℝ} (hh : 0 < h) (f g : WaveSpace) :
    AEStronglyMeasurable (wignerLp h f g) volume :=
  (wignerLp_continuous hh f g).aestronglyMeasurable

private theorem wigner_fatou {h : ℝ} (hh : 0 < h) {f g : WaveSpace} {u v : ℕ → WaveSpace}
    (hu : Tendsto u atTop (𝓝 f)) (hv : Tendsto v atTop (𝓝 g)) :
    eLpNorm (wignerLp h f g) 2 volume ≤
      liminf (fun n => eLpNorm (wignerLp h (u n) (v n)) 2 volume) atTop := by
  apply Lp.eLpNorm_lim_le_liminf_eLpNorm
    (f := fun n => wignerLp h (u n) (v n)) (μ := volume) (p := 2)
    (fun n => wigner_meas hh (u n) (v n)) _ (wigner_meas hh f g)
  exact ae_of_all _ (wignerLp_uniform hh hu hv).tendsto_at

set_option maxHeartbeats 500000 in
/-- Uniform convergence of the Wigner functions gives pointwise convergence
for Fatou's lemma in L². The Schwartz bound passes to arbitrary waves. -/
theorem wigner_mem_bound {h : ℝ} (hh : 0 < h) (f g : WaveSpace) :
    ∃ hm : MemLp (wignerLp h f g) 2 volume, ‖hm.toLp _‖ ≤ √((2*π*h)⁻¹) * ‖f‖ * ‖g‖ := by
  obtain ⟨u, hu⟩ := schwartz_sequence f
  obtain ⟨v, hv⟩ := schwartz_sequence g
  have hb : eLpNorm (wignerLp h f g) 2 volume ≤
      ENNReal.ofReal (√((2*π*h)⁻¹) * ‖f‖ * ‖g‖) := by
    refine (wigner_fatou hh hu hv).trans_eq ?_
    simp_rw [wigner_eLpNorm_schwartz hh]
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((hu.norm.const_mul √((2*π*h)⁻¹)).mul hv.norm)).liminf_eq
  have hm : MemLp (wignerLp h f g) 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr (hb.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hm, ?_⟩
  rw [Lp.norm_toLp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

#print axioms wigner_mem_bound
end Wigner.Walk
