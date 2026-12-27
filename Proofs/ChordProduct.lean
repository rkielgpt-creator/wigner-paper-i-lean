module
public import ChordUniform

@[expose] public section

/-!
# Multiplication by a radial perturbation on a closed annulus

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's proof of `bp:continuation` in `strip.tex` at 917b7d15, lines 81-91.
-/

open Set Metric
noncomputable section
namespace Wigner.Strip.Chord

lemma disk_analytic_annulus {r R : ℝ} (hr : 0 < r) :
    AnalyticOnNhd ℂ diskX {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ R} ∧
    AnalyticOnNhd ℂ diskY {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ R} := by
  have hne (w : ℂ) (hw : w ∈ {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}) : w ≠ 0 :=
    norm_pos_iff.mp (hr.trans_le hw.1)
  exact ⟨fun w hw => (analyticAt_id.add (analyticAt_id.inv (hne w hw))).div_const,
    fun w hw => (analyticAt_id.sub (analyticAt_id.inv (hne w hw))).div_const⟩

/-- One constant bounds both coordinates and their first derivatives for every
radial function with the stated estimates. -/
theorem diskError_mul {r R L : ℝ} (hr : 0 < r) (hL : 0 < L) :
    ∃ M : ℝ, 0 < M ∧ ∀ {ε : ℝ} {F : ℂ → ℂ}, 0 ≤ ε →
      (∀ w ∈ {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R},
        AnalyticAt ℂ F w ∧ ‖F w - 1‖ ≤ ε ∧ ‖deriv F w‖ ≤ L * ε) →
      ∀ w ∈ {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R},
        ‖F w * diskX w - diskX w‖ ≤ M * ε ∧ ‖F w * diskY w - diskY w‖ ≤ M * ε ∧
        ‖deriv (fun u => F u * diskX u) w - deriv diskX w‖ ≤ M * ε ∧
        ‖deriv (fun u => F u * diskY u) w - deriv diskY w‖ ≤ M * ε := by
  obtain ⟨hx, hy⟩ := disk_analytic_annulus (R := R) hr
  have hk : IsCompact {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ R} := by
    refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · exact fun w hw => mem_closedBall_zero_iff.mpr hw.2
  obtain ⟨A, ha⟩ := hk.exists_bound_of_continuousOn
    ((hx.continuousOn.prodMk hx.deriv.continuousOn).prodMk
      (hy.continuousOn.prodMk hy.deriv.continuousOn))
  let B := max 1 A
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨(L + 1) * B, by positivity, ?_⟩
  intro ε F hε hf w hw
  obtain ⟨hF, he, hd⟩ := hf w hw
  have hb : ‖((diskX w, deriv diskX w), (diskY w, deriv diskY w))‖ ≤ B :=
    (ha w hw).trans (le_max_right _ _)
  simp only [Prod.norm_def, max_le_iff] at hb
  have perturb (z : ℂ) (hz : ‖z‖ ≤ B) : ‖F w * z - z‖ ≤ ε * B := by
    rw [← sub_one_mul, norm_mul]
    exact mul_le_mul he hz (norm_nonneg _) hε
  have hM : ε * B ≤ (L + 1) * B * ε := by
    rw [add_mul, one_mul, add_mul, mul_comm ε]
    exact le_add_of_nonneg_left (by positivity)
  have deriv_bound (g : ℂ → ℂ) (hg : AnalyticAt ℂ g w) (hg' : ‖g w‖ ≤ B ∧ ‖deriv g w‖ ≤ B) :
      ‖deriv (fun u => F u * g u) w - deriv g w‖ ≤ (L + 1) * B * ε := by
    rw [deriv_fun_mul hF.differentiableAt hg.differentiableAt, add_sub_assoc]
    calc
      _ ≤ ‖deriv F w * g w‖ + ‖F w * deriv g w - deriv g w‖ := norm_add_le _ _
      _ ≤ L * ε * B + ε * B := by
        rw [norm_mul]
        exact add_le_add (mul_le_mul hd hg'.1 (norm_nonneg _) (by positivity)) (perturb _ hg'.2)
      _ = _ := by ring
  exact ⟨(perturb _ hb.1.1).trans hM, (perturb _ hb.2.1).trans hM,
    deriv_bound _ (hx w hw) hb.1, deriv_bound _ (hy w hw) hb.2⟩

#print axioms diskError_mul
end Wigner.Strip.Chord
