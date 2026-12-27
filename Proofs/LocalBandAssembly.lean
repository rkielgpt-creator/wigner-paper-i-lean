module
public import LocalBandPiece

@[expose] public section

/-! A uniform input-band bound for arbitrary finite selections of
normalized dyadic pieces, with the larger variable listed first. -/

noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV MeasureTheory Set

variable {d : ℕ} {r N R M P C C₀ : ℝ} {v : PhysicalH d}
  {U V : LocalFamily d} {ψ χ : ℕ × ℕ → ℝ → ℂ}

def bandPiece (U : LocalFamily d) (v : PhysicalH d) (ψ χ : ℕ × ℕ → ℝ → ℂ)
    (a b r : ℝ) (p : ℕ × ℕ) :=
  scaledPiece U v (ψ p) (χ p) a b (scale r p.1) (scale (scale r p.1) p.2)

def bandCost (P C R M : ℝ) : ℝ :=
  256*P^2*C*(16/7+2) + 4*P*shiftLoss P (max R (M*R*R))*(4/(1-highEnergyRatioDot)^2)

theorem band_mask_bound (hd : 0 < d) (hr : 0 < r) (hN : 0 < N)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hP : 0 ≤ P)
    (hU : ∀ w, Continuous (fun p : ℝ × ℝ => U p.1 p.2 w))
    (hV : Continuous (fun p : ℝ × ℝ => V p.1 p.2 v))
    (hv : ‖v‖ ≤ 1) (hband : Band N v)
    (hdiff : ∀ x y : ℝ, |x| ≤ 2*r → |y| ≤ 2*r →
      ‖U x y v - V x y v‖ ≤ C*N*|x| *|y| *(|x|+|y|))
    (hg : ∀ δ y : ℝ, 0 < δ → δ ≤ r → |y| ≤ 2*δ → axisShift hd U v δ y N R M)
    (a b : ℝ) (s : Finset (ℕ × ℕ))
    (hψ : ∀ p ∈ s, LocalBump (ψ p) P) (hχ : ∀ p ∈ s, LocalBump (χ p) P)
    (hcomp : ∀ t ⊆ s, ‖∑ p ∈ t, bandPiece V v ψ χ a b r p‖ ≤ C₀) :
    ‖∑ p ∈ s, bandPiece U v ψ χ a b r p‖ ≤ C₀ + bandCost P C R M := by
  rw [bandCost,← add_assoc]
  refine dyadic_mask_bound N r s _ _ (by positivity) (by
    unfold shiftLoss
    positivity) hcomp ?_ ?_
  · intro p hp
    have hd' := scale_pos hr p.1
    refine (scaledPiece_diff hN hC (scale_pos hd' p.2) (scale_le hd'.le p.2)
      (scale_le hr.le p.1) (hψ p hp) (hχ p hp) (hU v) hV hdiff a b).trans_eq ?_
    unfold scaleEnergy scale
    ring
  · intro p hp
    have hd' := scale_pos hr p.1
    apply scaledPiece_high hd hN hd' hR (hψ p hp) (hχ p hp) hU hv hband _ a b
    intro t ht
    apply hg _ _ hd' (scale_le hr.le p.1)
    rw [abs_mul,abs_of_pos (scale_pos hd' p.2),mul_comm]
    exact mul_le_mul (abs_le.mpr ht) (scale_le hd'.le p.2)
      (scale_pos hd' p.2).le (by norm_num)

#print axioms band_mask_bound
end Flandrin.Graph
