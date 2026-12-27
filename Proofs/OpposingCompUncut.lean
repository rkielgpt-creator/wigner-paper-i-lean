module
public import OpposingCompEstimates

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {M C a b c d r e K : ℝ} {u w : ℕ} {T : Finset Triple}

theorem totalCost_nonneg (hC : 0 ≤ C) (w u : ℕ) : 0 ≤ totalCost C w u := by
  have := rootCost_pos
  have := gridCost_pos
  have := gainCost_pos
  have := tailCost_nonneg
  unfold totalCost errorCost overlapFactor
  positivity

theorem widths (hp : Panel a b c d r) (e : ℝ) :
    ∃ w u : ℕ, b ≤ a*2^w ∧ upperDefect e b ≤ lowerDefect e a * 4^w ∧
      rightFreq e ≤ leftFreq e * 2^u := by
  have ha := hp.margin.trans hp.left
  have hd := lower_pos e ha
  have hx : 0 < leftFreq e := nearLeft_pos e
  obtain ⟨w,hw⟩ := pow_unbounded_of_one_lt (max (b/a) (upperDefect e b/lowerDefect e a))
    (by norm_num : (1:ℝ) < 2)
  obtain ⟨u,hu⟩ := pow_unbounded_of_one_lt (rightFreq e/leftFreq e) (by norm_num : (1:ℝ) < 2)
  refine ⟨w,u,?_,?_,?_⟩
  · rw [mul_comm,← div_le_iff₀ ha]
    exact (le_max_left _ _).trans hw.le
  · rw [mul_comm,← div_le_iff₀ hd]
    exact ((le_max_right _ _).trans hw.le).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) w)
  · rw [mul_comm,← div_le_iff₀ hx]
    exact hu.le

theorem estimated_square (hp : Panel a b c d r) (hM : 0 < M) (hC : 0 ≤ C)
    (hw : b ≤ a*2^w) (hd : upperDefect e b ≤ lowerDefect e a * 4^w)
    (hu : rightFreq e ≤ leftFreq e * 2^u)
    (hs : ∀ p ∈ T, 1 ≤ (dyadicParams M p).M)
    {G : Params → ℕ → ℝ → ℝ → ℂ} (I : Finset ℤ)
    (h : ∀ p ∈ T, ∀ n, 1 ≤ n → estimated e a b C M p n (G (dyadicParams M p) n)) :
    SquarePair I (fun i ℓ v g => scalarFiberPair G M T i (ℓ+1) v g) (totalCost C w u) := by
  classical
  let A : Blocks := fun p n =>
    if hn : p ∈ T ∧ 1 ≤ n then (h p hn.1 n hn.2).choose else 0
  have ht (p) (hp : p ∈ T) (n) (hn : 1 ≤ n) : A p n = (h p hp n hn).choose := by
    exact dite_eq_left (And.intro hp hn)
  have h₁ : Input M a b T A := by
    intro p hp n hn
    rw [ht p hp n hn]
    exact (h p hp n hn).choose_spec.2.1
  have h₂ : Strong M C T A := by
    intro p hp n hn
    rw [ht p hp n hn]
    exact (h p hp n hn).choose_spec.2.2.1
  have h₃ : Lost M (lowerDefect e a) (upperDefect e b) C T A := by
    intro p hp n hn
    rw [ht p hp n hn]
    exact (h p hp n hn).choose_spec.2.2.2.1
  have h₄ : Off M (lowerDefect e a) (upperDefect e b) (leftFreq e) (rightFreq e) C T A := by
    intro p hp n hn k
    unfold offOp
    rw [ht p hp n hn]
    exact (h p hp n hn).choose_spec.2.2.2.2 k
  have he : (fun i ℓ (v g : positiveEnergy) => scalarFiberPair G M T i (ℓ+1) v g) =
      orderPair T (applyPair A) := by
    funext i ℓ v f
    unfold scalarFiberPair orderPair applyPair
    apply Finset.sum_congr rfl
    intro p hp
    have hh := (Finset.mem_filter.mp hp).1
    rw [ht p hh (ℓ+1) (Nat.succ_pos _),L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(h p hh (ℓ+1) (Nat.succ_pos _)).choose_spec.1 (f:Data ℝ)] with u hu
    rw [hu,RCLike.inner_apply']
  have ha := hp.margin.trans hp.left
  rw [he]
  exact uncut_square hM hC hs ha hw (lower_pos e ha) hd (nearLeft_pos e) hu h₁ h₂ h₃ h₄ I

end Flandrin.OpposingTemporal.Stationary.Low.Comparable

