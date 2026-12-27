module
public import OpposingWideBessel

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap
open Flandrin.OpposingShell Flandrin.InverseCutoff Flandrin.OpposingCutoff.Small
open scoped Real

def wideRadius (x : Xspace 4) : ℝ := Real.sqrt (∑ i, (x i)^2)

theorem wide_symbol_value (m : EnergyMask) (r : ℝ) (x : Xspace 4) :
    (wideCutSymbol (m.physical 4 r)).value x =
      (m.fn ((wideRadius x/r)^2):ℂ) := by
  simp only [wideCutSymbol,EnergyMask.physical,← Finset.sum_div,
    wideRadius,div_pow,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),inv_mul_eq_div]

theorem wide_input_bessel {a b R : ℝ} {w : ℕ} (ha : 0 < a) (hb : 0 < b) (hR : 0 < R)
    (hw : 2*b ≤ a/2*2^w) :
    Bessel (fun i => (inputWindow a b R i).position) (overlapFactor w) := by
  apply wide_cutoff_bessel
  have h : Shells (fun i => wideCutSymbol (inputWindow a b R i))
      wideRadius (a/2*√R) 2 w := by
    intro i x hi
    change (wideCutSymbol ((annularMask a b).physical 4 (dyadic i*√R))).value x ≠ 0 at hi
    rw [wide_symbol_value] at hi
    have ht := mul_pos (dyadic_pos i) (Real.sqrt_pos.mpr hR)
    have hlo : a/2 ≤ wideRadius x/(dyadic i*√R) := by
      by_contra! hn
      have hn₀ : 0 ≤ wideRadius x/(dyadic i*√R) := div_nonneg (Real.sqrt_nonneg _) ht.le
      exact hi (by rw [annularMask_inner b ha hn₀ hn.le,Complex.ofReal_zero])
    have hhi : wideRadius x/(dyadic i*√R) ≤ 2*b := by
      by_contra! hn
      exact hi (by rw [annularMask_outer a hb hn.le,Complex.ofReal_zero])
    constructor
    · change a/2*√R*dyadic i ≤ wideRadius x
      exact (show a/2*√R*dyadic i = a/2*(dyadic i*√R) by ring).trans_le ((le_div_iff₀ ht).mp hlo)
    · change wideRadius x ≤ a/2*√R*dyadic i*2^w
      exact ((div_le_iff₀ ht).mp hhi).trans
        ((mul_le_mul_of_nonneg_right hw ht.le).trans_eq (by ring))
  exact h.overlap (by positivity) (by norm_num)

theorem wide_shell_synthesis {a b R B : ℝ} {w : ℕ} (ha : 0 < a) (hb : 0 < b) (hR : 0 < R)
    (hw : 2*b ≤ a/2*2^w) (hB : 0 ≤ B)
    (e : ℝ) (I : Finset ℤ) (H : ℤ → PhysOp 4) (h : ∀ i ∈ I, ‖H i‖ ≤ B) :
    let P := fun i => (inputWindow a b R i).position
    ‖∑ i ∈ I, (transform 4 e (P i)).comp ((H i).comp (P i))‖ ≤ ((w:ℝ)+1)*B := by
  intro P
  have h₁ := wide_input_bessel ha hb hR hw
  have h₂ := wide_swap_bessel h₁ e
  refine (shell_sum_of_analysis I (fun i => transform 4 e (P i)) H P
    (A:=(w:ℝ)+1) (B:=(w:ℝ)+1) hB h ?_ ?_).trans_eq ?_
  · intro x
    simpa only [mul_pow,overlapFactor,Real.sq_sqrt (by positivity : 0 ≤ (w:ℝ)+1)] using h₁.square I x
  · intro y
    simpa only [mul_pow,overlapFactor,Real.sq_sqrt (by positivity : 0 ≤ (w:ℝ)+1)] using h₂.square I y
  · rw [mul_right_comm,← sq,Real.sq_sqrt (by positivity)]

#print axioms wide_symbol_value
#print axioms wide_input_bessel
#print axioms wide_shell_synthesis
end Wigner.Opposing.Tube
