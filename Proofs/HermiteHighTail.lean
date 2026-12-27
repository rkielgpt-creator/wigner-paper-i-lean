module
public import HermiteTailGap

@[expose] public section

/-!
# Uniform upper-regime tail for all sufficiently large Hermite indices

The order m depends only on the ratio of the radii.  The estimates are
uniform in h, including throughout the high-energy part of the small-h
regime.
-/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Topology

private theorem gap_order {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    ∃ m : ℕ, (2*(m:ℝ)+1)*q^m ≤ 1/4 := by
  have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one 1 hq hq'
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one hq hq'
  obtain ⟨m, hm, hn⟩ := ((h₁.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16))).and
    (h₂.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8)))).exists
  simp only [pow_one] at hm
  exact ⟨m, by linarith⟩

private theorem large_index (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, 1/2 ≤ (1-(m:ℝ)/n)^m := by
  have h₁ : Tendsto (fun n : ℕ => (m:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun n : ℕ => (1-(m:ℝ)/n)^m) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub h₁).pow m
  exact h₂.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1))

private theorem moment_large_lower {h : ℝ} (hh : 0 < h) {n m : ℕ} (hn : 0 < n) (hm : m ≤ n)
    (hr : 1/2 ≤ (1-(m:ℝ)/n)^m) :
    (2*h*n)^m / 2 ≤ (2*(m:ℝ)+1) * hermiteMoment h n m := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  apply le_trans _ (moment_lower hh n m hm)
  rw [show 2*h*((n:ℝ)-m) = 2*h*n * (1-(m:ℝ)/n) by field_simp, mul_pow (2*h*n) _ m]
  exact (by simpa only [mul_one_div] using
    mul_le_mul_of_nonneg_left hr (show 0 ≤ (2*h*n)^m by positivity))

private theorem moment_large_upper {h : ℝ} (hh : 0 < h) {n m : ℕ} (hm : 2*m ≤ n) :
    hermiteMoment h n (2*m) ≤ (2^m)^2 * ((2*h*n)^m)^2 := by
  have hm' : ((2*m:ℕ):ℝ) ≤ n := by exact_mod_cast hm
  apply (moment_upper hh n (2*m)).trans
  rw [← mul_pow, ← mul_pow, ← pow_mul, Nat.mul_comm m 2]
  exact pow_le_pow_left₀ (by positivity)
    (by linarith only [mul_le_mul_of_nonneg_left hm' hh.le]) _

private theorem radius_moment {R S h : ℝ} (hs : 0 < S) {n m : ℕ} (he : S^2 ≤ 2*h*n)
    (ho : (2*(m:ℝ)+1)*(R^2/S^2)^m ≤ 1/4) :
    (2*(m:ℝ)+1)*(R^2)^m ≤ (2*h*n)^m/4 := by
  have hs' := sq_pos_of_pos hs
  apply le_trans _ (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs'.le he m)
    (by norm_num : (0:ℝ) ≤ 4))
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at ho
  linarith

private theorem high_gap {R S h : ℝ} (hh : 0 < h) (hs : 0 < S) {n m : ℕ}
    (hn : 0 < n) (hm : 2*m ≤ n) (hr : 1/2 ≤ (1-(m:ℝ)/n)^m)
    (he : S^2 ≤ 2*h*n) (ho : (2*(m:ℝ)+1)*(R^2/S^2)^m ≤ 1/4) :
    (R^2)^m + (2*h*n)^m / (4*(2*(m:ℝ)+1)) ≤ hermiteMoment h n m := by
  have hp : 0 < 2*(m:ℝ)+1 := by positivity
  apply (mul_le_mul_iff_of_pos_left hp).mp
  rw [mul_add, mul_div_assoc', show ((2*(m:ℝ)+1)*(2*h*n)^m)/(4*(2*(m:ℝ)+1)) =
    (2*h*n)^m/4 by field_simp]
  linarith only [radius_moment hs he ho, moment_large_lower hh hn (by omega) hr]

theorem high_tail_eventually {R S : ℝ} (hs : 0 < S) (hrs : R^2 < S^2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, 0 < h → S^2 ≤ 2*h*n →
      c ≤ hermiteTail h n R := by
  obtain ⟨m,ho⟩ := gap_order (show 0 ≤ R^2/S^2 by positivity) ((div_lt_one (by positivity)).mpr hrs)
  let C := 4*(2*(m:ℝ)+1)
  have hp : 0 < C := by unfold C; positivity
  refine ⟨1 / (C^2 * (2^m)^2), by positivity, ?_⟩
  filter_upwards [large_index m, eventually_ge_atTop (2*m), eventually_gt_atTop 0] with n hr hm hn
  intro h hh he
  have hw := high_gap hh hs hn hm hr he ho
  have ha := tail_from_moment hh n m R (by positivity) (by positivity)
    hw (moment_large_upper hh hm)
  apply (mul_le_mul_iff_of_pos_left
    (show 0 < (2^m)^2 * ((2*h*n)^m)^2 by positivity)).mp
  apply le_trans _ ha
  change _ ≤ ((2*h*n)^m / C)^2
  exact le_of_eq (by field_simp)

#print axioms high_tail_eventually
end Wigner.Fock
