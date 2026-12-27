module
public import OvalFlatObstruction
public import OvalFlatNegativeWave
public import Mathlib.Tactic.TFAE

@[expose] public section

/-! The exponential criterion for planar analytic ovals. -/
noncomputable section
namespace Wigner.Oval
open Real Filter Set Topology MeasureTheory Wigner.Fock
open scoped Pointwise

variable {K : Set ℂ}

/-- A nonzero even-order contact of order at least four forces a fixed
positive excess at every sufficiently large real dilation. -/
theorem flat_contact_forces_excess (hK : IsCompact K)
    {P : ℂ} {t : ℝ} {k : ℕ} {g : ℝ → ℝ} (hk : 4 ≤ k) (hA : 0 < g 0)
    (hg : HasContactGraph K P t k g) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ R : ℝ in atTop,
      δ ≤ localizationExcess (h := 1) zero_lt_one (hK.smul R) := by
  obtain ⟨u,hi,hn⟩ := negative_flat_polynomial_wave k hk hA
  exact flat_negative_forces_excess hK (by omega) hg hi hn

/-- Discrete exponential decay forces a regular analytic frontier with
nonzero turning determinant at every point. -/
theorem realAnalyticFrontier_of_discrete_excess (hK : IsCompact K) (hConv : Convex ℝ K)
    (hInt : (interior K).Nonempty) {a b c C : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hE : ∀ᶠ n : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
      (hK.smul (√(a*n+b))) ≤ C*exp (-c*n)) :
    RealAnalyticFrontier K := by
  by_contra hflat
  obtain ⟨_,_,_,k,hk,_,g,hg,hG⟩ := flat_contact_of_discrete_excess hK hConv hInt ha hc hE hflat
  obtain ⟨u,hi,hn⟩ := negative_flat_polynomial_wave k hk hg
  have ht : Tendsto (fun n : ℕ => a*n+b) atTop atTop :=
    tendsto_atTop_add_const_right atTop b (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
  have he : Tendsto (fun n : ℕ => C * exp (-c*n)) atTop (𝓝 0) := by
    have hp := tendsto_natCast_atTop_atTop.const_mul_atTop hc
    simpa only [Function.comp_def,neg_mul,mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hp)).const_mul C
  exact (not_lt_of_ge (flat_subgraph_nonneg hK (by omega) hG
    (Real.tendsto_sqrt_atTop.comp ht) he hE hi)) hn

/-- Each prescribed positive progression of squared radii gives the same
criterion, with no restriction on the shift. -/
theorem discrete_excess_iff_realAnalyticFrontier (hK : IsCompact K) (hConv : Convex ℝ K)
    (hInt : (interior K).Nonempty) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      localizationExcess (h := 1) zero_lt_one (hK.smul (√(a*n+b))) ≤ C*exp (-c*n)) ↔
    RealAnalyticFrontier K := by
  constructor
  · rintro ⟨C,c,_,hc,hE⟩
    exact realAnalyticFrontier_of_discrete_excess hK hConv hInt ha hc hE
  · intro hf
    obtain ⟨C,c,hC,hc,hE⟩ := real_analytic_oval_dilates_progression hK hConv hInt hf ha b
    exact ⟨C,c,hC,hc,hE.mono fun _ hn => hn.2⟩

/-- The physical spectral excess characterizes analytic ovals, both on
all sufficiently large real dilates and on one affine progression of squared radii. -/
theorem analytic_oval_exponential_equivalence (hK : IsCompact K) (hConv : Convex ℝ K)
    (hInt : (interior K).Nonempty) :
    List.TFAE [
      RealAnalyticFrontier K,
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ R : ℝ in atTop,
        localizationExcess (h := 1) zero_lt_one (hK.smul R) ≤ C*exp (-c*R^2),
      ∃ a c C b : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        localizationExcess (h := 1) zero_lt_one (hK.smul (√(a*n+b))) ≤ C*exp (-c*n)] := by
  tfae_have 1 → 2 := by
    intro hf
    obtain ⟨C,c,hC,hc,hE⟩ := real_analytic_oval_dilates hK hConv hInt hf
    exact ⟨C,c,hC,hc,hE.mono fun _ h => h.2.2⟩
  tfae_have 2 → 3 := by
    rintro ⟨C,c,hC,hc,hE⟩
    obtain ⟨A,d,hA,hd,h⟩ := localizationExcess_progression hK hC hc hE zero_lt_one 0
    exact ⟨1,d,A,0,zero_lt_one,hd,hA,h.mono fun _ hn => hn.2⟩
  tfae_have 3 → 1 := by
    rintro ⟨a,c,C,b,ha,hc,_,hE⟩
    exact realAnalyticFrontier_of_discrete_excess hK hConv hInt ha hc hE
  tfae_finish

#print axioms flat_contact_forces_excess
#print axioms realAnalyticFrontier_of_discrete_excess
#print axioms discrete_excess_iff_realAnalyticFrontier
#print axioms analytic_oval_exponential_equivalence
end Wigner.Oval
