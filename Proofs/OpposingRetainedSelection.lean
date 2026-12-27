module
public import OpposingRetainedOperator
public import OpposingMaskBound

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingGlobal
open scoped ContDiff

def retainedCut (x : ℝ) : ℝ := centeredBump 2 (by norm_num) x
def retainedShell (x : ℝ) : ℝ := retainedCut x - retainedCut (2*x)
def retainedIntermediate (l : ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  retainedCut (τ/unequalQ n) - retainedCut (τ/l)

theorem retained_cut_smooth : ContDiff ℝ ∞ retainedCut :=
  (centeredBump 2 (by norm_num)).contDiff

theorem retained_cut_range (x : ℝ) : retainedCut x ∈ Icc (0:ℝ) 1 :=
  ⟨centeredBump_nonneg _ _,centeredBump_le_one _ _⟩

theorem retained_cut_one (x : ℝ) (h : |x| ≤ 1) : retainedCut x = 1 :=
  centeredBump_one _ _ (by linarith)

theorem retained_cut_zero (x : ℝ) (h : 2 ≤ |x|) : retainedCut x = 0 :=
  centeredBump_zero _ _ h

theorem retained_shell_smooth : ContDiff ℝ ∞ retainedShell :=
  retained_cut_smooth.sub (retained_cut_smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => 2*x)))

theorem retained_shell_range (x : ℝ) : retainedShell x ∈ Icc (0:ℝ) 1 := by
  refine ⟨sub_nonneg.mpr ?_,(sub_le_self _ (retained_cut_range _).1).trans (retained_cut_range _).2⟩
  by_cases h : |x| ≤ 1
  · rw [retained_cut_one x h]
    exact (retained_cut_range _).2
  · rw [retained_cut_zero (2*x) (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)]
    exact (retained_cut_range _).1

theorem retained_shell_support (x : ℝ) (h : retainedShell x ≠ 0) :
    1/2 ≤ |x| ∧ |x| ≤ 2 := by
  unfold retainedShell at h
  have h2 : |2*x| = 2*|x| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  constructor
  · by_contra hn
    exact h (by rw [retained_cut_one x (by linarith),retained_cut_one (2*x) (by linarith),sub_self])
  · by_contra hn
    exact h (by rw [retained_cut_zero x (by linarith),retained_cut_zero (2*x) (by linarith),sub_self])

theorem retained_intermediate_smooth (l : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (retainedIntermediate l n) := by
  unfold retainedIntermediate
  exact (retained_cut_smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => x/unequalQ n))).sub
    (retained_cut_smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => x/l)))

theorem retained_intermediate_range {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1/2) (n : ℕ) (τ : ℝ) :
    retainedIntermediate l n τ ∈ Icc (0:ℝ) 1 := by
  refine ⟨sub_nonneg.mpr ?_,(sub_le_self _ (retained_cut_range _).1).trans (retained_cut_range _).2⟩
  have hq := unequalQ_one_le n
  by_cases h : |τ| ≤ unequalQ n
  · rw [retained_cut_one (τ/unequalQ n) (by
      rw [abs_div,abs_of_pos (by linarith : 0 < unequalQ n)]
      exact (div_le_one (by linarith)).mpr h)]
    exact (retained_cut_range _).2
  · rw [retained_cut_zero (τ/l) (by
      rw [abs_div,abs_of_pos hl]
      exact (le_div_iff₀ hl).mpr (by linarith))]
    exact (retained_cut_range _).1

theorem retained_intermediate_support {l τ : ℝ} (hl : 0 < l) (hl' : l ≤ 1/2) (n : ℕ)
    (hτ : 0 < τ) (h : retainedIntermediate l n τ ≠ 0) : τ ∈ Icc l (2*unequalQ n) := by
  have hq := unequalQ_one_le n
  have hq' : 0 < unequalQ n := by linarith
  unfold retainedIntermediate at h
  constructor
  · by_contra hn
    have ha : |τ/l| ≤ 1 := by rw [abs_of_pos (by positivity),div_le_one hl]; exact le_of_not_ge hn
    have hb : |τ/unequalQ n| ≤ 1 := by rw [abs_of_pos (by positivity),div_le_one hq']; linarith
    exact h (by rw [retained_cut_one _ hb,retained_cut_one _ ha,sub_self])
  · by_contra hn
    have ha : 2 ≤ |τ/l| := by rw [abs_of_pos (by positivity),le_div_iff₀ hl]; linarith
    have hb : 2 ≤ |τ/unequalQ n| := by rw [abs_of_pos (by positivity),le_div_iff₀ hq']; linarith
    exact h (by rw [retained_cut_zero _ hb,retained_cut_zero _ ha,sub_self])

theorem retained_detuning_telescope (K : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range K, retainedShell (x/unequalEta k)) =
      retainedCut x - retainedCut (unequalQ K*x) := by
  induction K with
  | zero => simp [unequalQ]
  | succ k ih =>
    have he : x/unequalEta k = unequalQ k*x := by unfold unequalEta unequalQ; field_simp
    have he' : unequalQ (k+1)*x = 2*(unequalQ k*x) := by unfold unequalQ; rw [pow_succ]; ring
    rw [Finset.sum_range_succ,ih,he,retainedShell,he']
    ring

theorem retained_frequency_telescope {n N : ℕ} (hn : n ≤ N) (l τ : ℝ) :
    retainedIntermediate l n τ + (∑ m ∈ Finset.Ioc n N, retainedShell (τ/unequalQ m)) =
      retainedIntermediate l N τ := by
  induction N, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have he : 2*(τ/unequalQ (m+1)) = τ/unequalQ m := by
      unfold unequalQ
      rw [pow_succ]
      field_simp
    rw [← Finset.insert_Ioc_right_eq_Ioc_add_one hm,Finset.sum_insert (by simp)]
    unfold retainedIntermediate at ih ⊢
    rw [retainedShell,he]
    linarith

#print axioms retained_cut_smooth
#print axioms retained_shell_smooth
#print axioms retained_shell_range
#print axioms retained_shell_support
#print axioms retained_intermediate_smooth
#print axioms retained_intermediate_range
#print axioms retained_intermediate_support
#print axioms retained_detuning_telescope
#print axioms retained_frequency_telescope
end Wigner.Opposing.Tube
