module
public import OpposingCompPartition

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace


variable {M a b c d x y C : ℝ} {w u : ℕ} {T : Finset Triple}

theorem raw_weight (hM : 0 < M) (ha : 0 < a) (hw : b ≤ a*4^w)
    (hc : 0 < c) (ht : d ≤ c*4^w) (hx : 0 < x) (hy : y ≤ x*2^u)
    (I J : Finset ℤ) (v : ℤ → Data ℝ) (f : Data ℝ) :
    ∑ i ∈ I, ∑ j ∈ J, ‖posOp (defect M c d j) (v i)‖ *
      ‖radial M a b j i (freqOp (nearBand x y i) f)‖ ≤
      ((w:ℝ)+1)*overlapFactor u * (√(∑ i ∈ I, ‖v i‖^2)*‖f‖) := by
  have hP (i : ℤ) : Bessel (fun j => radial M a b j i) (overlapFactor w) := by
    have he : (fun j => radial M a b j i) = radial M a b i := by
      funext j
      unfold radial
      rw [mul_right_comm]
    rw [he]
    exact radial_overlap hM ha hw i
  have h := (near_bessel hx hy).stack hP (hP 0).nonneg
  have hQ := window_norm J I (defect_overlap hM hc ht) v
  rw [Finset.sum_product,Finset.sum_comm,← Finset.sum_product' (f:=fun i j =>
    ‖posOp (defect M c d j) (v i)‖^2)] at hQ
  rw [← Finset.sum_product' (f:=fun i j => ‖posOp (defect M c d j) (v i)‖ *
    ‖radial M a b j i (freqOp (nearBand x y i) f)‖)]
  have he : overlapFactor w ^ 2 = (w:ℝ)+1 := sq_sqrt (by positivity)
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
    ((mul_le_mul hQ (h.root (I ×ˢ J) f) (sqrt_nonneg _)
      (mul_nonneg (hP 0).nonneg (sqrt_nonneg _))).trans_eq ?_)
  rw [← he]
  ring

abbrev Blocks := Triple → ℕ → Operator ℝ
def raw (M a b c d x y : ℝ) (A : Blocks)
    (p : Triple) (n : ℕ) (v f : positiveEnergy) :=
  ⟪posOp (defect M c d p.2.2) (v:Data ℝ),
    A p n (radial M a b p.2.2 p.1 (freqOp (nearBand x y p.1) (f:Data ℝ)))⟫_ℂ

/-- In raw energy coordinates we can localize input frequency at 1/q
first, then use bounded overlap in ρ for both position windows. -/
theorem raw_square (hM : 0 < M) (hC : 0 ≤ C)
    (ha : 0 < a) (hw : b ≤ a*4^w) (hc : 0 < c) (ht : d ≤ c*4^w)
    (hx : 0 < x) (hy : y ≤ x*2^u) (I : Finset ℤ) {A : Blocks}
    (h : ∀ p ∈ T, ∀ (n : ℕ), 1 ≤ n → ‖A p n‖ ≤ C * gain n (dyadicParams M p).kappa) :
    SquarePair I (orderPair T (raw M a b c d x y A))
      (C*gainCost*(((w:ℝ)+1)*overlapFactor u)) := by
  have hs := gainCost_pos.le
  have hu := mul_nonneg hC hs
  refine ⟨mul_nonneg hu (mul_nonneg (by positivity) (sqrt_nonneg _)),?_⟩
  intro ℓ v f
  let J := T.image (fun p => p.2.2)
  let n := ℓ+1
  have h₁ : 1 ≤ n := by unfold n; omega
  have h₂ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from h₁)
  have hq := raw_weight hM ha hw hc ht hx hy I J (fun i => (v i : Data ℝ)) (f:Data ℝ)
  rw [mul_assoc (C*gainCost)]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hq hu))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  refine one_row hM hC h₂ i _ (fun _ => by positivity)
    (fun p => raw M a b c d x y A p n (v i) f) ?_
  intro p hp hi
  unfold raw
  rw [hi]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (((A p n).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (h p hp n h₁) (norm_nonneg _))) (norm_nonneg _)

end Flandrin.OpposingTemporal.Stationary.Low.Comparable

