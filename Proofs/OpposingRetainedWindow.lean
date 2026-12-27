module
public import OpposingRetainedSelection

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingGlobal
open scoped ContDiff

/-- The index n is fixed before R. Only the upper frequency and lower
detuning endpoints N,K move with R. -/
structure RetainedScales (n : ℕ) (R : ℝ) (N K : ℕ) : Prop where
  lower : n ≤ N
  upper : Real.sqrt R ≤ 2*unequalQ N
  detune : 2*R ≤ unequalQ K
  frequency : ∀ m ∈ Finset.Ioc n N, (unequalQ m)^2 ≤ R

theorem retained_scales_exist (n : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ N K : ℕ, RetainedScales n R N K := by
  have hR0 := zero_lt_one.trans_le hR
  have hs : 1 ≤ Real.sqrt R := by simpa using Real.sqrt_le_sqrt hR
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near hs (by norm_num : (1:ℝ)<2)
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (2*R) (by norm_num : (1:ℝ)<2)
  refine ⟨max n m,K,le_max_left _ _,?_,hK.le,?_⟩
  · unfold unequalQ
    rw [pow_succ,mul_comm] at hm'
    exact hm'.le.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_max_right _ _)) (by norm_num))
  · intro i hi
    obtain ⟨hi₁,hi₂⟩ := Finset.mem_Ioc.mp hi
    have him : i ≤ m := (le_max_iff.mp hi₂).resolve_left (not_le.mpr hi₁)
    have hq : unequalQ i ≤ Real.sqrt R := (pow_le_pow_right₀
      (by norm_num : (1:ℝ) ≤ 2) him).trans hm
    exact (pow_le_pow_left₀ (zero_le_one.trans (unequalQ_one_le i)) hq 2).trans_eq
      (Real.sq_sqrt hR0.le)

def retainedTime (R τ : ℝ) : ℝ := 1 - retainedCut (τ/(1/R))
def retainedCore (e L R : ℝ) (p : ℝ × ℝ) : ℝ :=
  retainedCut ((p.2-center (shearB e) p.1)/(L*(1/R)))
def retainedDetuning (e : ℝ) (K : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, retainedShell (gamma (shearB e) p.1 p.2 / unequalEta k)

def retainedLow (R l : ℝ) (p : ℝ × ℝ) : ℝ :=
  retainedTime R p.1 * retainedCut (p.1/l)

def retainedNear (e L R l : ℝ) (N : ℕ) (p : ℝ × ℝ) : ℝ :=
  retainedTime R p.1 * retainedIntermediate l N p.1 * retainedCore e L R p

def retainedFar (e L R l : ℝ) (N K : ℕ) (p : ℝ × ℝ) : ℝ :=
  retainedTime R p.1 * retainedIntermediate l N p.1 *
    (1-retainedCore e L R p) * retainedDetuning e K p

def retainedWindow (e L R l : ℝ) (N K : ℕ) (p : ℝ × ℝ) : ℝ :=
  retainedLow R l p + retainedNear e L R l N p + retainedFar e L R l N K p

theorem retained_window_measurable (e L R l : ℝ) (N K : ℕ) :
    Measurable (retainedLow R l) ∧ Measurable (retainedNear e L R l N) ∧
    Measurable (retainedFar e L R l N K) ∧ Measurable (retainedWindow e L R l N K) := by
  have hc := retained_cut_smooth.continuous.measurable
  have hs := retained_shell_smooth.continuous.measurable
  have hi := (retained_intermediate_smooth l N).continuous.measurable
  unfold retainedWindow retainedLow retainedNear retainedFar retainedTime retainedCore
    retainedDetuning center gamma
  constructor
  · fun_prop
  constructor
  · fun_prop
  constructor <;> fun_prop

theorem retained_detuning_range (e : ℝ) (K : ℕ) (p : ℝ × ℝ) :
    retainedDetuning e K p ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => (retained_shell_range _).1
  · rw [retainedDetuning,retained_detuning_telescope]
    exact (sub_le_self _ (retained_cut_range _).1).trans (retained_cut_range _).2

theorem retained_window_range {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1/2)
    (e L R : ℝ) (N K : ℕ) (p : ℝ × ℝ) :
    retainedLow R l p ∈ Icc (0:ℝ) 1 ∧ retainedNear e L R l N p ∈ Icc (0:ℝ) 1 ∧
    retainedFar e L R l N K p ∈ Icc (0:ℝ) 1 ∧ retainedWindow e L R l N K p ∈ Icc (0:ℝ) 1 := by
  have ht : retainedTime R p.1 ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (retained_cut_range _).2,sub_le_self _ (retained_cut_range _).1⟩
  have hi := retained_intermediate_range hl hl' N p.1
  have hc : retainedCore e L R p ∈ Icc (0:ℝ) 1 := retained_cut_range _
  have hg := retained_detuning_range e K p
  have hx := retained_cut_range (p.1/l)
  have h0 : 0 ≤ retainedLow R l p := mul_nonneg ht.1 hx.1
  have hb := mul_nonneg ht.1 hi.1
  have h1 : 0 ≤ retainedNear e L R l N p := mul_nonneg hb hc.1
  have hd := mul_nonneg hb (sub_nonneg.mpr hc.2)
  have h2 : 0 ≤ retainedFar e L R l N K p := mul_nonneg hd hg.1
  have h3 := mul_le_of_le_one_right hd hg.2
  have h4 := (mul_le_of_le_one_right ht.1 (retained_cut_range (p.1/unequalQ N)).2).trans ht.2
  have hu : retainedLow R l p + retainedNear e L R l N p + retainedFar e L R l N K p ≤ 1 := by
    unfold retainedLow retainedNear retainedFar retainedIntermediate
    unfold retainedIntermediate at h3
    linarith only [h3,h4]
  exact ⟨⟨h0,by linarith⟩,⟨h1,by linarith⟩,⟨h2,by linarith⟩,⟨add_nonneg (add_nonneg h0 h1) h2,hu⟩⟩

#print axioms retained_scales_exist
#print axioms retained_window_measurable
#print axioms retained_detuning_range
#print axioms retained_window_range
end Wigner.Opposing.Tube
