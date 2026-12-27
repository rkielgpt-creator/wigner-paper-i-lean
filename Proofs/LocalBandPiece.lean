module
public import LocalShiftPhysical
public import LocalScalePiece
public import LocalScaleSplit

@[expose] public section

/-! One scale ordering in the local principal value estimate. The two
normalized bump profiles may be chosen separately for every pair. -/

noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV MeasureTheory Set

abbrev LocalFamily (d : ℕ) := ℝ → ℝ → (PhysicalH d ≃ₗᵢ[ℂ] PhysicalH d)

variable {d : ℕ} {r δ η N R M P C : ℝ} {v : PhysicalH d}
  {U V : LocalFamily d} {ψ χ : ℝ → ℂ}

def scaledPiece (U : LocalFamily d) (v : PhysicalH d) (ψ χ : ℝ → ℂ)
    (a b δ η : ℝ) : PhysicalH d :=
  productPiece ψ χ (a*δ) (b*η) (fun t s => U (δ*t) (η*s) v)

def axisShift (hd : 0 < d) (U : LocalFamily d) (v : PhysicalH d)
    (δ y N R M : ℝ) : Prop :=
  ∀ h k : ℝ, h ∈ Icc (-4:ℝ) 4 → k ∈ Icc (-4:ℝ) 4 →
    1 < N*|δ^3*h*k| → ShiftDifferential hd
      (twiceShift (fun t => U (δ*t) y) h k v) (δ^3*h*k) R M

theorem scaledPiece_high (hd : 0 < d) (hN : 0 < N) (hδ : 0 < δ) (hR : 0 ≤ R)
    (hψ : LocalBump ψ P) (hχ : LocalBump χ P)
    (hU : ∀ w, Continuous (fun p : ℝ × ℝ => U p.1 p.2 w))
    (hv : ‖v‖ ≤ 1) (hband : Band N v)
    (hg : ∀ s ∈ Icc (-2:ℝ) 2, axisShift hd U v δ (η*s) N R M)
    (a b : ℝ) :
    ‖scaledPiece U v ψ χ a b δ η‖ ≤
      4*P*shiftLoss P (max R (M*R*R)) * (1+N*δ^3)^(-1/8:ℝ) := by
  rw [scaledPiece,productPiece,mul_assoc (4*P)]
  apply hχ.axis_bound
  intro s hs
  have hc (w : PhysicalH d) : Continuous (fun t => U (δ*t) (η*s) w) :=
    (hU w).comp (show Continuous (fun t => (δ*t,η*s)) by fun_prop)
  exact band_oscillatory_bound hd hψ (fun t => U (δ*t) (η*s)) hc hN hδ hR
    v hv hband (hg s hs) a

private theorem scaled_range (hδ : 0 < δ) {t : ℝ} (ht : t ∈ Icc (-2:ℝ) 2) :
    |δ*t| ≤ 2*δ := by
  rw [abs_mul,abs_of_pos hδ,mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ht) hδ.le

theorem scaledPiece_diff (hN : 0 < N) (hC : 0 ≤ C)
    (hη : 0 < η) (hδη : η ≤ δ) (hδ : δ ≤ r)
    (hψ : LocalBump ψ P) (hχ : LocalBump χ P)
    (hU : Continuous (fun p : ℝ × ℝ => U p.1 p.2 v))
    (hV : Continuous (fun p : ℝ × ℝ => V p.1 p.2 v))
    (hdiff : ∀ x y : ℝ, |x| ≤ 2*r → |y| ≤ 2*r →
      ‖U x y v - V x y v‖ ≤ C*N*|x| *|y| *(|x|+|y|)) (a b : ℝ) :
    ‖scaledPiece U v ψ χ a b δ η - scaledPiece V v ψ χ a b δ η‖ ≤
      (256*P^2*C) * (N*δ^2*η) := by
  have hu : Continuous (fun p : ℝ × ℝ => (δ*p.1,η*p.2)) := by fun_prop
  have hδ' := hη.trans_le hδη
  refine (hψ.product_diff hχ (a*δ) (b*η) (fun t s => U (δ*t) (η*s) v)
    (fun t s => V (δ*t) (η*s) v) (hU.comp hu) (hV.comp hu)
    (C := C*N*(2*δ)*(2*η)*(4*δ)) ?_).trans_eq (by ring)
  intro t ht s hs
  have hx := scaled_range hδ' ht
  have hy := scaled_range hη hs
  apply (hdiff _ _ (by linarith) (by linarith)).trans
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hx (by positivity))
    hy (by positivity) (by positivity)) (by linarith) (by positivity) (by positivity)

#print axioms scaledPiece_high
#print axioms scaledPiece_diff
end Flandrin.Graph
