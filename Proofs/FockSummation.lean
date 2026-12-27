module
public import CircleParseval

@[expose] public section

/-!
# Passing nonnegative coefficient sums through Gaussian integration
-/
noncomputable section

namespace Wigner.Fock
open Set Real MeasureTheory

theorem hasSum_grid {f : ℕ × ℕ → ℝ} {g : ℕ → ℝ} {a : ℝ}
    (hn : ∀ i, 0 ≤ f i) (h : ∀ m, HasSum (fun n => f (n,m)) (g m)) (hg : HasSum g a) :
    HasSum f a := by
  apply (Equiv.prodComm ℕ ℕ).hasSum_iff.mp
  let F := f ∘ (Equiv.prodComm ℕ ℕ)
  have e (m : ℕ) : (∑' n, F (m,n)) = g m := (h m).tsum_eq
  have H : Summable F := (summable_prod_of_nonneg (fun i => hn _)).mpr
    ⟨fun m => (h m).summable, hg.summable.congr fun m => (e m).symm⟩
  rw [H.hasSum_iff, H.tsum_prod]
  simp_rw [e]
  exact hg.tsum_eq

theorem hasSum_circle {f : ℕ → ℂ → ℝ} {g : ℂ → ℝ}
    (hf : ∀ n, Continuous (f n)) (hg : Continuous g)
    (hn : ∀ n z, 0 ≤ f n z) (hs : ∀ z, HasSum (fun n => f n z) (g z)) (r : ℝ) :
    HasSum (fun n => circleAverage (f n) 0 r) (circleAverage g 0 r) := by
  let u := circleMap 0 r
  let F := fun n t => f n (u t)
  have hc : Continuous u := continuous_circleMap _ _
  have h : HasSum (fun n => ∫ t in 0..2*π, F n t) (∫ t in 0..2*π, g (u t)) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence F
    · intro n
      exact ((hf n).comp hc).aestronglyMeasurable
    · intro n
      filter_upwards with t _
      rw [Real.norm_eq_abs, abs_of_nonneg (hn n (u t))]
    · filter_upwards with t _
      exact (hs _).summable
    · have he (t : ℝ) : (∑' n, F n t) = g (u t) := (hs _).tsum_eq
      simp_rw [he]
      exact (hg.comp hc).intervalIntegrable _ _
    · filter_upwards with t _
      exact hs _
  exact h.const_smul ((2*π)⁻¹ : ℝ)

theorem radial_moment {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (∫ r in Ioi (0 : ℝ), 2 * π * r * (r ^ (2*n) * exp (-a * r ^ 2))) =
      π * (a ^ (n+1))⁻¹ * n.factorial := by
  have hm := mono_moment ha n
  have hpos : 0 < (∫ z : ℂ, ‖z‖ ^ (2*n) * exp (-a * ‖z‖ ^ 2)) := by
    rw [hm]
    positivity
  rw [← hm, circle_polar hpos.ne']
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  congr 1
  symm
  apply circleAverage_const_on_circle
  intro z hz
  rw [mem_sphere_zero_iff_norm.mp hz, abs_of_pos (show 0 < r from hr)]

/-- A countable nonnegative radial expansion of a circle average can be
integrated without any conditional exchange of limits. -/
theorem radial_sum {ι : Type*} [Countable ι] {a : ℝ} (ha : 0 < a) (k : ι → ℕ)
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) {g : ℂ → ℝ} (hg : 0 < ∫ z, g z)
    (hs : ∀ r : ℝ, 0 < r →
      HasSum (fun i => c i * (r ^ (2*k i) * exp (-a * r ^ 2))) (circleAverage g 0 r)) :
    HasSum (fun i => c i * (π * (a ^ (k i + 1))⁻¹ * (k i).factorial)) (∫ z, g z) := by
  let F := fun i r => c i * (2 * π * r * (r ^ (2*k i) * exp (-a * r ^ 2)))
  let G := fun r => 2 * π * r * circleAverage g 0 r
  have he : (∫ z, g z) = ∫ r in Ioi (0 : ℝ), G r := circle_polar hg.ne'
  have hs' (r : ℝ) (hr : 0 < r) : HasSum (fun i => F i r) (G r) := by
    apply ((hs r hr).mul_left (2*π*r)).congr_fun
    intro i
    exact mul_left_comm _ _ _
  have H : HasSum (fun i => ∫ r in Ioi (0 : ℝ), F i r) (∫ r in Ioi (0 : ℝ), G r) := by
    apply MeasureTheory.hasSum_integral_of_dominated_convergence F
    · intro i
      exact (show Continuous (F i) by unfold F; fun_prop).aestronglyMeasurable
    · intro i
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hci := hc i
      have hr' : 0 < r := hr
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F i r by unfold F; positivity)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact (hs' r hr).summable
    · have hint : IntegrableOn G (Ioi (0 : ℝ)) :=
        Classical.byContradiction fun hn => hg.ne' (he.trans (integral_undef hn))
      apply hint.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact (hs' r hr).tsum_eq.symm
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact hs' r hr
  rw [he]
  apply H.congr_fun
  intro i
  unfold F
  rw [integral_const_mul, radial_moment ha]

#print axioms radial_sum

end Wigner.Fock
