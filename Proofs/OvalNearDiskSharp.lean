module
public import OvalNearDiskUpper
public import OvalNearDiskOptimality

@[expose] public section

/-! Exact exponent range in the canonical planar theorem bp:local.
The positive direction is the quantitative upper theorem. The necessity
uses strict all-dilation examples at every larger exponent. -/
noncomputable section
namespace Wigner.Oval.BoundaryQuotient
open Set Real Metric Wigner.Fock
open scoped Pointwise

/-- For the physical excess assumption at integer squared dilations,
the permissible uniform powers are exactly those at most 1-b/critical. -/
theorem near_disk_power_iff {b C : ℝ} {N : ℕ}
    (hb : 0 < b) (hbc : b < critical) (hC : 0 ≤ C) (hN : 1 ≤ N) (α : ℝ) :
    (∃ D > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ K : Set ℂ, ∀ hK : IsCompact K, Convex ℝ K →
        closedBall 0 1 ⊆ K → K ⊆ closedBall 0 (1+δ) →
        (∀ k : ℕ, N ≤ k → localizationExcess (h := 1) zero_lt_one
          (hK.smul (√(k : ℝ))) ≤ C * exp (-(k : ℝ))) →
        ∃ (r : ℝ → ℝ) (f : ℂ → ℂ), HasRadialMask K r ∧
          Function.Periodic f (2 * (π : ℂ)) ∧ AnalyticOnNhd ℂ f {z | |z.im| < b} ∧
          (∀ t : ℝ, f t = ↑(r t)) ∧
          ∀ z : ℂ, |z.im| < b → ‖f z - 1‖ ≤ D * δ ^ α) ↔
      α ≤ 1-b/critical := by
  constructor
  · rintro ⟨D,_,δ₀,hδ₀,hall⟩
    by_contra! hα
    obtain ⟨δ,hδ,hs,K,hK,_,hc,_,hi,ho,hE,_,hbad⟩ := near_disk_optimality hb hα D hδ₀
    have hobs (k : ℕ) (hk : N ≤ k) :
        localizationExcess (h := 1) zero_lt_one (hK.smul (√(k : ℝ))) ≤ C * exp (-(k : ℝ)) := by
      have hp : 0 < k := hN.trans hk
      rw [(hE _ (by positivity)).2]
      exact mul_nonneg hC (exp_pos _).le
    obtain ⟨r,f,hm,_,hf,ht,hu⟩ := hall δ hδ hs.le K hK hc hi ho hobs
    obtain ⟨z,hz,hgt⟩ := hbad r f hm hf ht
    exact hgt.not_ge (hu z hz)
  · intro hα
    obtain ⟨D,hD,δ₀,hδ₀,hall⟩ := near_disk_upper hb hbc hC N
    refine ⟨D,hD,min δ₀ 1,lt_min hδ₀ zero_lt_one,?_⟩
    intro δ hδ hs K hK hc hi ho hobs
    obtain ⟨hs₀,hs₁⟩ := le_min_iff.mp hs
    obtain ⟨r,f,hm,hp,hf,ht,hu⟩ := hall δ hδ hs₀ K hK hc hi ho hobs
    exact ⟨r,f,hm,hp,hf,ht,fun z hz => (hu z hz).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hδ hs₁ hα) hD.le)⟩

#print axioms near_disk_power_iff

end Wigner.Oval.BoundaryQuotient
