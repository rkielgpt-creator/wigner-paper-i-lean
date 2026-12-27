module
public import OpposingCompOff

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace


variable {M a b c d x y C : ℝ} {w : ℕ} {T : Finset Triple} {A : Blocks}

def Strong (M C : ℝ) (T : Finset Triple) (A : Blocks) :=
  ∀ p ∈ T, ∀ (n : ℕ), 1 ≤ n → ‖A p n‖ ≤ C * gain n (dyadicParams M p).kappa

def Input (M a b : ℝ) (T : Finset Triple) (A : Blocks) :=
  ∀ p ∈ T, ∀ (n : ℕ), 1 ≤ n →
    (A p n).comp (posOp (energyWindow a b (inputScale (dyadicParams M p)))) = A p n

def Off (M c d x y C : ℝ) (T : Finset Triple) (A : Blocks) :=
  ∀ p ∈ T, ∀ (n : ℕ), 1 ≤ n → ∀ k,
    ‖offOp M c d x y k A p n‖ ≤ C * offRate k / (dyadicParams M p).M

def Lost (M c d C : ℝ) (T : Finset Triple) (A : Blocks) :=
  ∀ p ∈ T, ∀ (n : ℕ), 1 ≤ n →
    ‖A p n - (posOp (defect M c d p.2.2)).comp (A p n)‖ ≤ C / (dyadicParams M p).M^3

theorem error_operators (hM : 0 < M) (hC : 0 ≤ C) (hs : ∀ p ∈ T, 1 ≤ (dyadicParams M p).M)
    {B : ℤ → ℤ → Operator ℝ} (hb : ∀ j, Bessel (B j) b) (h : Strong M C T A)
    (hy : 0 ≤ y) (h₂ : ∀ p ∈ T, ∀ (n : ℕ), 1 ≤ n → ‖A p n‖ ≤ C*y/(dyadicParams M p).M)
    (he : ∀ p ∈ T, ∀ (n : ℕ), 1 ≤ n → ∀ f, A p n (B (mIndex p) p.1 f) = A p n f)
    (I : Finset ℤ) :
    SquarePair I (orderPair T (applyPair A)) (errorCost (C*√y) b) := by
  refine error_square hM (by positivity) hs I hb ?_
  intro p hp n hn v f
  have hh := interpolate (norm_nonneg _) hC hy (h p hp n hn) (h₂ p hp n hn)
  unfold applyPair
  rw [← he p hp n hn]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (((A p n).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hh (norm_nonneg _))) (norm_nonneg _)

theorem off_square (hM : 0 < M) (hC : 0 ≤ C) (hs : ∀ p ∈ T, 1 ≤ (dyadicParams M p).M)
    (h : Strong M C T A) (ho : Off M c d x y C T A) (k : ℤ) (I : Finset ℤ) :
    SquarePair I (orderPair T (applyPair (offOp M c d x y k A))) (errorCost C 1*tail k) := by
  have h₁ : Strong M C T (offOp M c d x y k A) := by
    intro p hp n hn
    exact (norm_cut _ _).trans ((cut_back _ _).trans (h p hp n hn))
  rw [show errorCost C 1*tail k = errorCost (C*√(offRate k)) 1 by
    rw [sqrt_offRate,errorCost,errorCost]; ring]
  refine error_operators hM hC hs (B:=fun _ i => freqOp (wholeBand (i+k)))
    (fun _ => whole_bessel _) h₁ (by unfold offRate; positivity)
    (fun p hp n hn => ho p hp n hn k) ?_ I
  intro p _ n _ f
  simp only [offOp,ContinuousLinearMap.comp_apply,off_project]

def defectError (M c d : ℝ) (A : Blocks) : Blocks :=
  fun p n => A p n - (posOp (defect M c d p.2.2)).comp (A p n)

theorem defect_square (hM : 0 < M) (hC : 0 ≤ C) (hs : ∀ p ∈ T, 1 ≤ (dyadicParams M p).M)
    (ha : 0 < a) (hw : b ≤ a*2^w) (h : Strong M C T A) (hi : Input M a b T A)
    (ho : Lost M c d C T A) (I : Finset ℤ) :
    SquarePair I (orderPair T (applyPair (defectError M c d A)))
      (errorCost (2*C) (overlapFactor w)) := by
  let B (j i : ℤ) := posOp (energyWindow a b (M*dyadic j*2^i))
  have hb (j : ℤ) : Bessel (B j) (overlapFactor w) :=
    (energyWindow_overlap ha (mul_pos hM (dyadic_pos _)) (by norm_num : (1:ℝ) < 2) hw).analysis
      (LinearIsometryEquiv.refl ℂ _)
  have h₁ : Strong M (2*C) T (defectError M c d A) := by
    intro p hp n hn
    unfold defectError
    refine (norm_sub_le _ _).trans ((add_le_add (h p hp n hn)
      ((norm_cut _ _).trans (h p hp n hn))).trans_eq ?_)
    ring
  rw [show (2*C) = (2*C)*√(1:ℝ) by rw [sqrt_one,mul_one] ]
  refine error_operators hM (by positivity) hs hb h₁ zero_le_one ?_ ?_ I
  · intro p hp n hn
    refine (ho p hp n hn).trans ?_
    have ht := hs p hp
    apply div_le_div₀ (by positivity) (by linarith) (zero_lt_one.trans_le ht)
    exact le_self_pow₀ ht (by decide)
  · intro p hp n hn f
    have he : A p n (B (mIndex p) p.1 f) = A p n f := by
      have hh := hi p hp n hn
      rw [input_grid] at hh
      exact DFunLike.congr_fun hh f
    exact congrArg (fun u => u - posOp (defect M c d p.2.2) u) he

end Flandrin.OpposingTemporal.Stationary.Low.Comparable

