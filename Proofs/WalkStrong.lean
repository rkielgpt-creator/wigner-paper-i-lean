module
public import WalkWeylDefs
public import WignerUniform

@[expose] public section

/-!
# Strong joint continuity of planar parity

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team following the bounded
planar team's walk.tex 58-59 at cb87dfbe. We use Account 5's uniform
Wigner convergence (WignerUniform) and L² parity pairing (WignerParity).
-/

noncomputable section
namespace Wigner.Walk
open Wigner.Fock Real Filter Topology

/-- For each fixed test vector, evaluate the uniformly converging Wigner
transforms at the varying center. -/
theorem continuous_parity_inner {h : ℝ} (hh : 0 < h) (f : WaveSpace) :
    Continuous (fun x : ℂ × WaveSpace => inner ℂ (parity h x.1 x.2) f) := by
  have hw : Continuous (fun x : ℂ × WaveSpace => wignerLp h f x.2 x.1) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (wignerLp_uniform hh (tendsto_const_nhds (x := f)) (continuous_snd.tendsto x)).tendsto_comp
      (wignerLp_continuous hh f x.2).continuousAt (continuous_fst.tendsto x)
  have hn : (π:ℂ) * h ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero) (Complex.ofReal_ne_zero.mpr hh.ne')
  simpa only [Pi.mul_def, wignerLp_inner, mul_inv_cancel_left₀ hn, parity] using
    (continuous_const.mul hw : Continuous (fun x : ℂ × WaveSpace =>
      ((π:ℂ) * h) * wignerLp h f x.2 x.1))

/-- Parity preserves the norm, so continuity of the pairings gives
continuity in the L² norm even when the wave function also varies. -/
theorem continuous_parity {h : ℝ} (hh : 0 < h) :
    Continuous (fun x : ℂ × WaveSpace => parity h x.1 x.2) := by
  have hd (f : WaveSpace) : Continuous (fun x : ℂ × WaveSpace => dist (parity h x.1 x.2) f) := by
    have hs : Continuous (fun x : ℂ × WaveSpace => dist (parity h x.1 x.2) f ^ 2) := by
      simp only [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), LinearIsometry.norm_map,
        RCLike.re_to_complex]
      exact ((continuous_snd.norm.pow 2).sub
        (continuous_const.mul (Complex.continuous_re.comp (continuous_parity_inner hh f)))).add
          continuous_const
    simpa only [Real.sqrt_sq dist_nonneg] using hs.sqrt
  apply continuous_iff_continuousAt.mpr
  intro x
  exact tendsto_iff_dist_tendsto_zero.mpr ((hd (parity h x.1 x.2)).tendsto' x 0 (dist_self _))

#print axioms continuous_parity_inner
#print axioms continuous_parity
end Wigner.Walk
