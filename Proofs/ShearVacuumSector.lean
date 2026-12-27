module
public import WignerOpposingTubeLowGaussianDot

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open Set

/-- One concrete sector suffices for all the coefficient estimates, and
for the low Cartesian residual after the true frequency substitution. -/
theorem common_physical_sector {b : ℝ} (hb : 1 ≤ b) :
    ∃ δ m : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < m ∧
    (∀ r g z : ℝ, 0 ≤ r → r ≤ δ → |g| ≤ δ → 1/2 ≤ z → z ≤ 2 →
      let p : BandPoint := ((r,g),z)
      p ∈ normalizedDomain b ∧ ∀ i : BandPart, m < bandDz (bandCoeff b i) p) ∧
    (∀ n : ℕ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {R q z t : ℝ} (X Y : Fin 4 → ℝ),
        0 < R → 1/R ≤ q → q ≤ δ → 1/2 ≤ z → z ≤ 2 → 0 < t →
        |gamma b (q*z) t| ≤ δ →
        ‖iteratedFDeriv ℝ n (fun p => Complex.exp (lowResidualExponent b X Y p))
          ((1/R)/q, ((q, gamma b (q*z) t),z))‖ ≤
          C * Real.exp (-c * (squareNorm X + squareNorm Y))) ∧
    (∀ i : HighImagPart, ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {σ q z t : ℝ}, 0 < σ → 0 < q → 1/q ≤ δ → σ*q ≤ 1 →
        1/2 ≤ z → z ≤ 2 → |gamma b (q*z) t| ≤ δ →
        ‖iteratedFDeriv ℝ n (highImagCoeff b i)
          ((σ/q,σ*q), ((1/q,gamma b (q*z) t),z))‖ ≤ C) := by
  obtain ⟨d,m,hd,hm,hmem,_⟩ := bandCoeff_uniform_jets hb
  let δ := min d 1
  have hδ : 0 < δ := lt_min hd one_pos
  have hδ' : δ ≤ 1 := min_le_right _ _
  let K := Metric.closedBall (0:ℝ×ℝ) d ×ˢ Icc (1/2:ℝ) 2
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hsub : K ⊆ normalizedDomain b := fun p hp => (hmem p hp).1
  have hbox {r g z : ℝ} (hr : 0 ≤ r) (hr' : r ≤ δ) (hg : |g| ≤ δ)
      (hz : 1/2 ≤ z) (hz' : z ≤ 2) : ((r,g),z) ∈ K := by
    refine ⟨?_, hz, hz'⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    simp only [Real.norm_eq_abs, abs_of_nonneg hr]
    exact (max_le hr' hg).trans (min_le_left _ _)
  refine ⟨δ,m,hδ,hδ',hm,?_,?_,?_⟩
  · intro r g z hr hr' hg hz hz'
    exact hmem _ (hbox hr hr' hg hz hz')
  · intro n
    obtain ⟨C,c,hC,hc,hh⟩ := low_actual_gaussian_all_jets hb hK hsub n
    refine ⟨C,c,hC,hc,?_⟩
    intro R q z t X Y hR hRq hq hz hz' ht hg
    have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hRq
    exact hh X Y hR hRq hq0 (hq.trans hδ') (by linarith) hz' ht
      (hg.trans hδ') (hbox hq0.le hq hg hz hz')
  · intro i n
    obtain ⟨C,hC,hh⟩ := high_residual_uniform_jets (zero_lt_one.trans_le hb) hK hsub i n
    refine ⟨C,hC,?_⟩
    intro σ q z t hσ hq hq' hν hz hz' hg
    have hq1 : 1 ≤ q := (div_le_one hq).mp (hq'.trans hδ')
    have hσ1 : σ ≤ 1 := (le_mul_of_one_le_right hσ.le hq1).trans hν
    have ha : σ/q ≤ 1 := (div_le_one hq).mpr (hσ1.trans hq1)
    exact hh _ ⟨⟨⟨by positivity,ha⟩,⟨by positivity,hν⟩⟩,hbox (by positivity) hq' hg hz hz'⟩

#print axioms common_physical_sector
end Wigner.Opposing.Tube

