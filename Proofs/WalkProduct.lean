module
public import WalkArea
public import WalkDisplacement
public import WalkVacuum
public import WalkLaplace

@[expose] public section

/-!
# The ordered parity product on physical L²
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team following the bounded
planar team's walk.tex 59-73 at cb87dfbe. The rightmost factor acts first.
Mathlib's inner product is linear in the second slot.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Fock

def ordered (h : ℝ) (zs : List ℂ) (f : WaveSpace) : WaveSpace :=
  zs.foldr (fun z u => parity h z u) f

lemma ordered_cons (h : ℝ) (z : ℂ) (zs : List ℂ) (f : WaveSpace) :
    ordered h (z::zs) f = parity h z (ordered h zs f) := rfl

theorem parity_disp (h : ℝ) (z : ℂ) (f : WaveSpace) :
    parity h z f = disp h (2*z) (parity h 0 f) := by
  simp only [disp, mul_div_cancel_left₀ _ (two_ne_zero : (2:ℂ) ≠ 0)]
  change parity h z f = parity h z (parity h 0 (parity h 0 f))
  rw [show parity h 0 (parity h 0 f) = f from parity_involutive h _ _ f]

private lemma phase_step (h S : ℝ) (a z : ℂ) :
    weylPhase h (4*S) * weylPhase h (wedge (2*a) (2*(z-2*a)) / 2) =
      weylPhase h (4*(-wedge z a / 2 + S)) := by
  rw [weylPhase, weylPhase, weylPhase, ← Complex.exp_add]
  congr 1
  simp [wedge, Complex.mul_re, Complex.mul_im]
  ring

set_option maxHeartbeats 800000 in
theorem ordered_product (h : ℝ) (c : ℂ) (zs : List ℂ) (f : WaveSpace) :
    ordered h zs (disp h c f) =
      disp h c (weylPhase h (4 * area (steps c zs)) •
        disp h (2 * (steps c zs).sum) ((parity h 0)^[zs.length] f)) := by
  induction zs with
  | nil =>
    have h0 : disp h 0 f = f := by
      simp only [disp, zero_div]
      exact parity_involutive h _ _ f
    simp [ordered, weylPhase, h0]
  | cons z zs ih =>
    rw [ordered_cons, ih, parity_conj, map_smul, parity_conj, parity_disp h (z-c-_) _,
      disp_mul, smul_smul, phase_step, steps_sum_cons, area_steps_cons, List.length_cons,
      Function.iterate_succ_apply']
    rw [show 2 * (steps c zs).sum + 2 * (z-c-2 * (steps c zs).sum) = 2 * (z-c-(steps c zs).sum) by ring]


def probe {h : ℝ} (hh : 0 < h) (c : ℂ) := disp h c (hermiteLp hh 0)

theorem ordered_overlap {h : ℝ} (hh : 0 < h) (c : ℂ) (zs : List ℂ) :
    inner ℂ (probe hh c) (ordered h zs (probe hh c)) =
      Complex.exp (-phase (endpointSq c zs) (area (steps c zs)) / h) := by
  unfold probe
  rw [ordered_product, LinearIsometry.inner_map_map, inner_smul_right,
      Function.iterate_fixed (vacuum_parity hh), vacuum_overlap hh,
      Complex.ofReal_exp, weylPhase, ← Complex.exp_add]
  congr 1
  unfold phase endpointSq
  push_cast
  ring

#print axioms ordered_product
#print axioms ordered_overlap
end Wigner.Walk
