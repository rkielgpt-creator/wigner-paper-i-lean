module
public import OpposingCompGrid
public import OpposingLowSquareWindows

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {a b c d M : ℝ} {w : ℕ} {I J : Finset ℤ}

/-- The position cutoff at defect 4 − U/M of order ρ². -/
def defect (M c d : ℝ) (j : ℤ) : Symbol ℝ where
  value x := (energyWindow c d (M*4^j)).value (4*M-x)
  measurable := (energyWindow c d _).measurable.comp (by fun_prop)
  bound _ := (energyWindow c d _).bound _

def radial (M a b : ℝ) (j i : ℤ) := posOp (energyWindow a b (M*4^j*4^i))

theorem defect_overlap (hM : 0 < M) (hc : 0 < c) (hd : d ≤ c*4^w) :
    Bessel (fun j => posOp (defect M c d j)) (overlapFactor w) := by
  have hh : Shells (defect M c d) (fun x => 4*M-x) (M*c) 4 w := by
    intro j x hx
    have hm : 4*M-x ∈ Icc (M*4^j*c) (M*4^j*d) := by
      by_contra hn
      exact hx (by simp [defect,energyWindow,hn])
    exact ⟨by rw [mul_right_comm]; exact hm.1,
      hm.2.trans ((mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ M*4^j)).trans_eq
        (by ring))⟩
  exact (hh.overlap (mul_pos hM hc) (by norm_num)).analysis (LinearIsometryEquiv.refl ℂ _)

theorem radial_overlap (hM : 0 < M) (ha : 0 < a) (hb : b ≤ a*4^w)
    (j : ℤ) : Bessel (radial M a b j) (overlapFactor w) :=
  (energyWindow_overlap ha (show 0 < M*4^j by positivity) (by norm_num : (1:ℝ) < 4) hb).analysis
    (LinearIsometryEquiv.refl ℂ _)

theorem window_norm (J I : Finset ℤ) {D : ℤ → Operator ℝ} {x : ℝ}
    (hd : Bessel D x) (v : ℤ → Data ℝ) :
    √(∑ p ∈ J ×ˢ I, ‖D p.1 (v p.2)‖^2) ≤ x*√(∑ i ∈ I, ‖v i‖^2) := by
  rw [Finset.sum_product,Finset.sum_comm]
  have h : ∑ i ∈ I, ∑ j ∈ J, ‖D j (v i)‖^2 ≤ x^2 * ∑ i ∈ I, ‖v i‖^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hd.square J (v i)).trans_eq (mul_pow x _ _)
  exact (Real.sqrt_le_sqrt h).trans_eq
    (by rw [Real.sqrt_mul (sq_nonneg _),sqrt_sq hd.nonneg])

theorem double_weight {D : ℤ → Operator ℝ} {P : ℤ → ℤ → Operator ℝ}
    {B : ℤ → Operator ℝ} {x y z : ℝ} (I J : Finset ℤ) (hd : Bessel D x)
    (hp : ∀ j, Bessel (P j) y) (hb : Bessel B z) (v : ℤ → Data ℝ) (f : Data ℝ) :
    ∑ i ∈ I, ∑ j ∈ J, ‖D j (v i)‖ * ‖P j i (B j f)‖ ≤
      x*y*z * (√(∑ i ∈ I, ‖v i‖^2)*‖f‖) := by
  rw [Finset.sum_comm,← Finset.sum_product' (f:=fun j i => ‖D j (v i)‖ * ‖P j i (B j f)‖)]
  have h := hb.stack hp (hp 0).nonneg
  exact (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ((mul_le_mul (window_norm J I hd v)
    (h.root (J ×ˢ I) f) (sqrt_nonneg _) (mul_nonneg hd.nonneg (sqrt_nonneg _))).trans_eq (by ring))

end Flandrin.OpposingTemporal.Stationary.Low.Comparable

