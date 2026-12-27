module
public import FixedCountFirst
public import FixedEulerPhaseAdapterDot

@[expose] public section

/-! # A third-derivative oscillatory integral estimate

At each step remove a single middle interval containing all points below
the next threshold. Bound its length by the mean value theorem.
-/
noncomputable section
namespace Flandrin.FixedCount.Oscillation
open MeasureTheory Set
open WignerPaperIFixedEuler.Augmented

theorem short_interval {a b T L : ℝ} (hab : a ≤ b) (hL : 0 < L)
    {g d : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (d x) x)
    (h₁ : ∀ x ∈ Icc a b, L ≤ |d x|) (ha : |g a| ≤ T) (hb : |g b| ≤ T) :
    b-a ≤ 2*T/L := by
  rcases hab.eq_or_lt with h|h
  · rw [h,sub_self]
    exact div_nonneg (mul_nonneg zero_le_two ((abs_nonneg _).trans ha)) hL.le
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope g d h hc.continuousOn (fun x _ => hg x)
  have hh := h₁ x (Ioo_subset_Icc_self hx)
  rw [hx',abs_div,abs_of_pos (sub_pos.mpr h),le_div_iff₀ (sub_pos.mpr h)] at hh
  rw [le_div_iff₀ hL,mul_comm]
  exact hh.trans ((abs_sub _ _).trans ((add_le_add hb ha).trans_eq (two_mul _).symm))

theorem lift_bound {a b T L B : ℝ} (hab : a ≤ b) (hL : 0 < L)
    (hT : 0 < T) (hB : 0 ≤ B)
    {f g d : ℝ → ℝ} (hf : Continuous f) (hg : ∀ x, HasDerivAt g (d x) x)
    (h₁ : ∀ x ∈ Icc a b, L ≤ |d x|)
    (h : ∀ l u, a ≤ l → l ≤ u → u ≤ b → (∀ x ∈ Icc l u, T ≤ |g x|) →
      ‖∫ x in l..u, wave f x‖ ≤ B) :
    ‖∫ x in a..b, wave f x‖ ≤ 2*B + 2*T/L := by
  have hw := wave_continuous hf
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  let S := Icc a b ∩ {x | |g x| ≤ T}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_le hc.abs continuous_const)
  by_cases hne : S.Nonempty
  · obtain ⟨l,hl⟩ := hS.exists_isLeast hne
    obtain ⟨u,hu⟩ := hS.exists_isGreatest hne
    have hal : a ≤ l := hl.1.1.1
    have hub : u ≤ b := hu.1.1.2
    have hlu : l ≤ u := hl.2 hu.1
    have hlo : ‖∫ x in a..l, wave f x‖ ≤ B := by
      rcases hal.eq_or_lt with ha|ha
      · simpa [ha] using hB
      apply h a l le_rfl hal (hlu.trans hub)
      have hs : Ico a l ⊆ {x | T ≤ |g x|} := by
        intro x hx
        change T ≤ |g x|
        exact le_of_not_gt fun hgt => hx.2.not_ge (hl.2
          ⟨⟨hx.1,hx.2.le.trans (hlu.trans hub)⟩,hgt.le⟩)
      have hr := closure_minimal hs (isClosed_le continuous_const hc.abs)
      rw [closure_Ico ha.ne] at hr
      exact fun _ hx => hr hx
    have hhi : ‖∫ x in u..b, wave f x‖ ≤ B := by
      rcases hub.eq_or_lt with hb|hb
      · simpa [hb] using hB
      apply h u b (hal.trans hlu) hub le_rfl
      have hs : Ioc u b ⊆ {x | T ≤ |g x|} := by
        intro x hx
        change T ≤ |g x|
        exact le_of_not_gt fun hgt => hx.1.not_ge (hu.2
          ⟨⟨(hal.trans hlu).trans hx.1.le,hx.2⟩,hgt.le⟩)
      have hr := closure_minimal hs (isClosed_le continuous_const hc.abs)
      rw [closure_Ioc hb.ne] at hr
      exact fun _ hx => hr hx
    have hmid : ‖∫ x in l..u, wave f x‖ ≤ 2*T/L := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := 1) (fun x _ => (wave_norm f x).le)).trans ?_
      rw [one_mul,abs_of_nonneg (sub_nonneg.mpr hlu)]
      exact short_interval hlu hL hg (fun x hx => h₁ x (Icc_subset_Icc hal hub hx))
        hl.1.2 hu.1.2
    have hi (x y : ℝ) := hw.intervalIntegrable (μ := volume) x y
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi a u) (hi u b),
      ← intervalIntegral.integral_add_adjacent_intervals (hi a l) (hi l u)]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add hlo hmid)) hhi).trans_eq ?_)
    ring
  · have hb := h a b le_rfl hab le_rfl (fun x hx =>
      le_of_not_gt fun ht => hne ⟨x,hx,ht.le⟩)
    exact hb.trans (by linarith only [hB,show 0 < 2*T/L by positivity])

theorem second_bound {a b L : ℝ} (hab : a ≤ b) (hL : 0 < L)
    {f g d : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (d x) x) (hd : Continuous d)
    (h₂ : ∀ x ∈ Icc a b, L^2 ≤ |d x|) :
    ‖∫ x in a..b, wave f x‖ ≤ 10/L := by
  have hc := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  refine (lift_bound hab (pow_pos hL 2) hL (B := 4/L) (by positivity) hc hg h₂ ?_).trans_eq ?_
  · intro l u hal hlu hub h
    exact first_bound hlu hL hf hg hd h fun x hx =>
      abs_pos.mp ((pow_pos hL 2).trans_le (h₂ _ (Icc_subset_Icc hal hub hx)))
  · field_simp
    ring

theorem third_bound {a b L : ℝ} (hab : a ≤ b) (hL : 0 < L)
    {f g d w : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (d x) x) (hd : ∀ x, HasDerivAt d (w x) x)
    (h₃ : ∀ x ∈ Icc a b, L^3 ≤ |w x|) :
    ‖∫ x in a..b, wave f x‖ ≤ 22/L := by
  have hc := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  have hd' := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  refine (lift_bound hab (pow_pos hL 3) (pow_pos hL 2) (B := 10/L)
    (by positivity) hc hd h₃ ?_).trans_eq ?_
  · exact fun _ _ _ hlu _ h => second_bound hlu hL hf hg hd' h
  · field_simp
    ring

#print axioms third_bound
end Flandrin.FixedCount.Oscillation
