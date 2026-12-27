module
public import OpposingShellScales

@[expose] public section

noncomputable section
namespace Flandrin.OpposingShell
open Real Finset
open scoped ComplexConjugate InnerProductSpace
variable {ι κ τ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory ContinuousLinearMap
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable {R k M : ℝ} {w : ℕ}

variable {Q D F : ℤ → Symbol X} {P : ℤ → ℤ → Symbol X}

/-- Shell geometry in the actual input and output variables. The two
Fourier shells are at q√R and ρ√R, the input position shell at qρ√R
and the output position defect 4−‖x‖²/R at ρ². -/
structure Supports (R : ℝ) (w : ℕ) (Q D : ℤ → Symbol X)
    (P : ℤ → ℤ → Symbol X) (F : ℤ → Symbol X) : Prop where
  outputFreq : ∃ a, 0 < a ∧ Shells Q (fun x => ‖x‖) (a*√R) 2 w
  inputFreq : ∃ a, 0 < a ∧ Shells F (fun x => ‖x‖) (a*√R) 2 w
  outputPos : ∃ a, 0 < a ∧ Shells D (fun x => 4-‖x‖^2/R) a 4 w
  inputPos : ∃ a, 0 < a ∧ ∀ j, Shells (fun i => P i j)
    (fun x => ‖x‖) (a*dyadic j*√R) 2 w

def retained (L Q D : ℤ → Symbol X) (P : ℤ → ℤ → Symbol X) (F : ℤ → Symbol X)
    (x : Key R k) (H : Operator X) :=
  ordered (output L Q) (fun j => posOp (D j)) (fun i j => posOp (P i j))
    (fun j => freqOp (F j)) (pair x) H

theorem retained_apply (L : ℤ → Symbol X) (x : Key R k) (H : Operator X) (f : Data X) :
    retained L Q D P F x H f =
    freqOp (L (pair x).1) (freqOp (Q (pair x).1)
      (posOp (D (pair x).2) (H
        (posOp (P (pair x).1 (pair x).2) (freqOp (F (pair x).2) f))))) := rfl

/-- §6.8 ordered two-index summation at fixed κ. The bound is uniform
over finite selections, the ambient dimension, R and κ. A contractive
Fourier multiplier depending only on q may act on the left. -/
theorem double_shell (hR : 0 < R) (h : Supports R w Q D P F)
    (L : ℤ → Symbol X) (s : Finset (Key R k)) {H : Key R k → Operator X}
    (hM : 0 ≤ M) (hh : ∀ i ∈ s, ‖H i‖ ≤ M) :
    ‖∑ i ∈ s, retained L Q D P F i (H i)‖ ≤ ((w:ℝ)+1)^2*M := by
  obtain ⟨a,ha,hq⟩ := h.outputFreq
  obtain ⟨b,hb,hf⟩ := h.inputFreq
  obtain ⟨c,hc,hd⟩ := h.outputPos
  obtain ⟨d,hd',hp⟩ := h.inputPos
  have ht : (1:ℝ) < 2 := by norm_num
  have hQ := output_bessel L (hq.overlap (by positivity) ht)
  have hF := (hf.overlap (by positivity) ht).analysis (pl X)
  let I := LinearIsometryEquiv.refl ℂ (Data X)
  have hD := (hd.overlap hc (by norm_num)).adjoint I
  have hP (j : ℤ) : Bessel (fun i => posOp (P i j)) (overlapFactor w) :=
    ((hp j).overlap (mul_pos (mul_pos hd' (dyadic_pos j)) (sqrt_pos.mpr hR)) ht).analysis I
  have hi := double_sum hQ hD hP (sqrt_nonneg _) hF (pair_injective hR) s hM hh
  have he : overlapFactor w * overlapFactor w = (w:ℝ)+1 := by
    rw [← sq,overlapFactor,Real.sq_sqrt (by positivity)]
  rw [he,show ((w:ℝ)+1)*M*((w:ℝ)+1) = ((w:ℝ)+1)^2*M by ring] at hi
  exact hi

end Flandrin.OpposingShell
