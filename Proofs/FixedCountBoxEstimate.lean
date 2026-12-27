module
public import FixedCountScale

@[expose] public section

/-! # Lemma 1.5 for arbitrary signed clipped boxes

The argument works for all positive coordinate radii. Only one active
column of radius R is needed. Neither tensor symmetry nor upper bounds
on the remaining radii are necessary for this lemma.
-/
noncomputable section
namespace Flandrin.FixedCount.Oscillator
open MeasureTheory Set WignerPaperIFixedEuler.Augmented Oscillation Radial

def height (R : ℝ) := (1+Real.log R) ^ (1/5:ℝ)

theorem height_eq {R : ℝ} (hr : 1 ≤ R) : Real.log R = (height R)^5 - 1 := by
  have hp : 0 ≤ 1+Real.log R := add_nonneg zero_le_one (Real.log_nonneg hr)
  rw [height, one_div,show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,
    Real.rpow_inv_natCast_pow hp (by decide)]
  ring

def SignedBox {ι : Type*} (s l u : ι → ℝ) : Prop :=
  ∀ i, (s i ≤ l i ∧ u i ≤ 2*s i) ∨ (-(2*s i) ≤ l i ∧ u i ≤ -s i)

theorem scaled_box {ι : Type*} {s l u : ι → ℝ} (hs : ∀ i, 0 < s i)
    (hb : SignedBox s l u) :
    (∀ i, (u/s) i - (l/s) i ≤ 1) ∧
    ∀ t ∈ Icc (l/s) (u/s), ∀ i, |t i| ∈ Icc (1:ℝ) 2 := by
  constructor
  · intro i
    rw [Pi.div_apply,Pi.div_apply,← sub_div,div_le_iff₀ (hs i)]
    rcases hb i with h|h <;> linarith [h.1,h.2]
  · intro t ht i
    have h₁ := (div_le_iff₀ (hs i)).mp (ht.1 i)
    have h₂ := (le_div_iff₀ (hs i)).mp (ht.2 i)
    rcases hb i with h|h
    · have ha : 1 ≤ t i := le_of_mul_le_mul_right (by linarith [h.1]) (hs i)
      rw [abs_of_pos (zero_lt_one.trans_le ha)]
      exact ⟨ha,le_of_mul_le_mul_right (by linarith [h.2]) (hs i)⟩
    · have ha : 1 ≤ -t i := le_of_mul_le_mul_right (by linarith [h.2]) (hs i)
      rw [abs_of_neg (by linarith : t i < 0)]
      exact ⟨ha,le_of_mul_le_mul_right (by linarith [h.1]) (hs i)⟩

variable {ρ : Type*} [Fintype ρ] {m : ℕ}

theorem box_rescaled (T : Fin (m+1) → Fin (m+1) → Fin (m+1) → ℝ)
    (energy : ρ → ℝ) (b : ρ → Vec (m+1)) (θ : Vec (m+1)) (j : Fin (m+1))
    {R h : ℝ} (hR : 0 < R) (he : Real.log R = h^5-1)
    (hh : threshold ≤ h) (hm : (m:ℝ)+1 ≤ h)
    (hE : ∀ i, 1 ≤ energy i) (hb : ∀ i k, 0 ≤ b i k)
    (htau : 0 ≤ T j j j)
    (hcol : columnSq b j = R^2 ∨ cubicWeight energy b (T j j j) j = R^3)
    {l u : Vec (m+1)} (hl : ∀ k, u k-l k ≤ 1)
    (hx : ∀ t ∈ Icc l u, ∀ k, |t k| ∈ Icc (1:ℝ) 2) :
    ‖∫ t in Icc l u, scalar (rescaledCubic T) b energy θ t‖ ≤ 3 * Real.exp (-h/2) := by
  by_cases hy : ∃ k, Real.exp (2*h) ≤ columnSq b k
  · obtain ⟨k,hk⟩ := hy
    exact box_large_column (by unfold rescaledCubic;fun_prop) b energy θ hl
      (fun t ht i => (hx t ht i).1) k h hk
  push Not at hy
  have hh₀ := threshold_ge.trans hh
  have hs (k) : columnSq b k < (Real.exp h)^2 := by
    rw [sq,← Real.exp_add,← two_mul]
    exact hy k
  have hcol' : cubicWeight energy b (T j j j) j = R^3 := by
    apply hcol.resolve_left
    have hm₁ := budget_bounds hh₀
    have hv : h ≤ Real.log R := by
      apply le_trans _ (log_large hh he)
      linarith only [hm₁.2,hh₀,le_self_pow₀ hm₁.1 (by decide : (4:ℕ) ≠ 0)]
    have hr : Real.exp h ≤ R := (Real.exp_le_exp.mpr hv).trans_eq (Real.exp_log hR)
    exact (lt_of_lt_of_le (hs j) (pow_le_pow_left₀ (Real.exp_pos _).le hr 2)).ne
  refine (box_small_columns T energy b θ j hR he hh hm hE hb (fun i => (hs i).le)
    htau hcol' hl hx).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

/-- Lemma 1.5. The first assertion holds at every scale, even below one.
For the decay assertion any column j with one normalized weight suffices. -/
theorem fc_box (T : Fin (m+1) → Fin (m+1) → Fin (m+1) → ℝ)
    (energy : ρ → ℝ) (a : ρ → Vec (m+1)) (θ : Vec (m+1))
    {s l u : Vec (m+1)} (hs : ∀ i, 0 < s i) (hbox : SignedBox s l u)
    (hE : ∀ i, 1 ≤ energy i) (ha : ∀ i k, 0 ≤ a i k)
    (j : Fin (m+1)) (htau : 0 ≤ T j j j)
    (hcol : columnSq a j = 1 ∨ cubicWeight energy a (T j j j) j = 1) :
    (‖∫ t in Icc l u, scalar (rescaledCubic T) a energy θ t‖ ≤ 1) ∧
    (1 ≤ s j → threshold*((m:ℝ)+1) ≤ height (s j) →
      ‖∫ t in Icc l u, scalar (rescaledCubic T) a energy θ t‖ ≤
        3 * Real.exp (-height (s j)/2)) := by
  rw [box_scale s hs l u,integral_scale measurableSet_Icc s hs]
  obtain ⟨hl,hx⟩ := scaled_box hs hbox
  refine ⟨box_trivial _ _ _ _ hl (fun t ht i => (hx t ht i).1),?_⟩
  intro hR hh
  have hm : 1 ≤ (m:ℝ)+1 := by simp
  have hh' := (le_mul_of_one_le_right (zero_le_one.trans threshold_ge) hm).trans hh
  have hm' := (le_mul_of_one_le_left (zero_le_one.trans hm) threshold_ge).trans hh
  refine box_rescaled (tensorScale s T) energy (rowScale s a) (s*θ) j (hs j) (height_eq hR) hh' hm' hE
    (fun i k => mul_nonneg (hs k).le (ha i k)) ?_ ?_ hl hx
  · unfold tensorScale
    have := hs j
    positivity
  · rw [column_scale,weight_scale]
    exact hcol.imp (fun h => by rw [h,mul_one]) (fun h => by rw [h,mul_one])

#print axioms fc_box
end Flandrin.FixedCount.Oscillator
