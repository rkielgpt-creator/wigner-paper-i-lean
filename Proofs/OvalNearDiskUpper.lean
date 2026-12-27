module
public import OvalNearDiskExcess

@[expose] public section

/-! Quantification over all sufficiently small disk perturbations.
Both the perturbation threshold and the prefactor are independent of the body. -/
noncomputable section
namespace Wigner.Oval.BoundaryQuotient
open Set Filter Topology Real MeasureTheory Metric Wigner.Fock
open scoped Pointwise

/-- Logarithmic smallness threshold at a fixed start index. -/
def logThreshold (b C : ℝ) (N : ℕ) : ℝ :=
  max 1 (max (2/(critical-b)) (max (critical*N) (max (log (6/(1-exp (-b))))
    (2/(1-b/critical) * log (64*stripConstant b C/(exp (-b)*(1-b/critical)))))))

/-- The quantitative extension and derivative estimates hold uniformly for
every body within the specified threshold. -/
theorem near_disk_uniform_strip {b C δ : ℝ} {N : ℕ} {K : Set ℂ}
    (hb : 0 < b) (hbc : b < critical) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hs : δ ≤ exp (-logThreshold b C N))
    (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : closedBall 0 1 ⊆ K) (ho : K ⊆ closedBall 0 (1+δ))
    (hE : ∀ k : ℕ, N ≤ k → localizationExcess (h := 1) zero_lt_one
      (hK.smul (√(k : ℝ))) ≤ C * exp (-(k : ℝ))) :
    StripEstimate (diskRadius K) b (log (1/δ)) (stripConstant b C * δ ^ (1-b/critical)) := by
  have hth : logThreshold b C N ≤ log (1/δ) := by
    rw [one_div, log_inv]
    exact le_neg.mpr ((log_le_iff_le_exp hδ).mpr hs)
  simp only [logThreshold, max_le_iff] at hth
  obtain ⟨hL,hwide,hN,hsep,hsize⟩ := hth
  exact near_disk_strip_of_excess hK hc (ball_subset_closedBall.trans hi) ho hC hE
    hb hbc hδ rfl hL hwide hN hsep hsize

/-- The fixed-strip upper assertion of the planar near-disk theorem.
The real trace is the radial function of the original physical mask.
The theorem also permits a start index of zero. -/
theorem near_disk_upper {b C : ℝ} (hb : 0 < b) (hbc : b < critical) (hC : 0 ≤ C) (N : ℕ) :
    ∃ D > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ K : Set ℂ, ∀ hK : IsCompact K, Convex ℝ K →
        closedBall 0 1 ⊆ K → K ⊆ closedBall 0 (1+δ) →
        (∀ k : ℕ, N ≤ k → localizationExcess (h := 1) zero_lt_one
          (hK.smul (√(k : ℝ))) ≤ C * exp (-(k : ℝ))) →
        ∃ (r : ℝ → ℝ) (f : ℂ → ℂ), HasRadialMask K r ∧
          Function.Periodic f (2 * (π : ℂ)) ∧ AnalyticOnNhd ℂ f {z | |z.im| < b} ∧
          (∀ t : ℝ, f t = ↑(r t)) ∧
          ∀ z : ℂ, |z.im| < b → ‖f z - 1‖ ≤ D * δ ^ (1-b/critical) := by
  refine ⟨stripConstant b C,lt_of_lt_of_le (by norm_num) (stripConstant_ge hb hbc C),
    exp (-logThreshold b C N),exp_pos _,?_⟩
  intro δ hδ hs K hK hc hi ho hE
  obtain ⟨f,hp,_,ha,ht,he,_⟩ := near_disk_uniform_strip hb hbc hC hδ hs hK hc hi ho hE
  have hl : 1 ≤ log (1/δ) := by
    rw [one_div,log_inv]
    exact (le_max_left _ _ : (1:ℝ) ≤ logThreshold b C N).trans
      (le_neg.mpr ((log_le_iff_le_exp hδ).mpr hs))
  have hL : 0 < log (1/δ) := by linarith
  have hm : b < b + 1/(8*log (1/δ)) := lt_add_of_pos_right _ (by positivity)
  exact ⟨profile (diskRadius K),f,diskRadius_mask hδ hK hc (ball_subset_closedBall.trans hi) ho,
    hp, fun z hz => ha z (lt_trans (show |z.im| < b from hz) hm),ht,
    fun z hz => he z (hz.trans hm).le⟩

#print axioms near_disk_uniform_strip
#print axioms near_disk_upper

end Wigner.Oval.BoundaryQuotient
