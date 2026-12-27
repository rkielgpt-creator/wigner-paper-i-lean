module
public import SupplementGraphStreetMask
public import CompareScalar

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV Set InverseCutoff
open scoped Topology Matrix.Norms.Operator ContDiff Real

variable {d : ℕ}

structure StreetProfile (M : ℕ → ℝ) (ψ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  annulus : ∀ t : ℝ, |t| ≤ 1/2 ∨ 2 ≤ |t| → ψ t = 0
  cancel : (∫ t, ψ t) = 0
  jets : ∀ n : ℕ, ∀ t : ℝ, ‖iteratedDeriv n ψ t‖ ≤ M n

variable {M : ℕ → ℝ} {ψ : ℝ → ℂ}

theorem StreetProfile.bump (h : StreetProfile M ψ) :
    LocalBump ψ (max (M 0) (M 1)) := by
  refine ⟨fun t ht => h.annulus t (Or.inr (le_of_not_ge fun h' => ht (abs_le.mp h'))),
    fun t => ?_,deriv ψ,fun t => (h.smooth.differentiable (by simp) t).hasDerivAt,
    h.smooth.continuous_deriv (by simp),fun t => ?_⟩
  · simpa only [iteratedDeriv_zero] using (h.jets 0 t).trans (le_max_left (M 0) (M 1))
  · simpa only [iteratedDeriv_one] using (h.jets 1 t).trans (le_max_right (M 0) (M 1))

theorem street_profile_family :
    ∃ M : ℕ → ℝ, ∀ a r v : ℝ, 0 < a → 0 < r → 0 ≤ v → v*r ≤ 1 →
      ∀ j : ℕ, StreetProfile M (oddProfile a r v j) := by
  choose M _ hM using profile_uniform
  refine ⟨M,?_⟩
  intro a r v ha hr hv hw j
  obtain ⟨hu,ht⟩ := oddProfile_params ha hr hv hw j
  let u := scale r j/(scale r j+a)
  let t := v*scale r j
  exact ⟨profile_smooth.comp (show ContDiff ℝ ∞ (fun z : ℝ => ((u,t),z)) by fun_prop),
    fun _ => profile_support _ _,profile_cancel _ _, fun n => hM n _ hu _ ht⟩

theorem street_normalized :
    ∃ M : ℕ → ℝ, ∀ R r : ℝ, 1 ≤ R → 0 < r → r ≤ 1 → ∀ n j : ℕ,
      StreetProfile M (normalizedOdd R r n j) := by
  obtain ⟨M,hM⟩ := street_profile_family
  refine ⟨M,?_⟩
  intro R r hR hr hr' n j
  obtain ⟨ha,hv,hw⟩ := normalizedOdd_parameters hR hr' n
  exact hM _ _ _ ha hr hv hw j

/-- A localized estimate on Sp(2) × ℝ² for finite doubly cancelling
annular arrays. The ambient translation has no oscillatory character. -/
def ModeStreet (e : ℝ) : Prop :=
  ∀ M : ℕ → ℝ, ∃ ρ R u L : ℝ, 0 < ρ ∧ 0 < R ∧ 0 < u ∧
    ∀ r : ℝ, 0 < r → r ≤ u → ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
      (∀ p ∈ s, StreetProfile M (ψ p)) → (∀ p ∈ s, StreetProfile M (χ p)) →
      StreetMask Measure.haar (spWindow 1 ρ) (spWindow 1 ρ) (modeSurface e) s ψ χ r R L

theorem ModeStreet.scalar {e : ℝ} (h : ModeStreet e) : modeScalarInput e := by
  obtain ⟨M,hM⟩ := street_normalized
  obtain ⟨ρ,R,u,L,hρ,hR,hu,hs⟩ := h M
  refine ⟨ρ,min 1 (min u (R/2)),streetCost R L,hρ,by positivity,Real.sqrt_nonneg _,?_⟩
  intro N r hN hr hr' n a b s
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hr'
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₂
  have hx (p : MaskIndex) (_ : p ∈ s) : StreetProfile M (largerProfile N r n p) :=
    hM N r hN hr h₁ n p.1
  have hy (p : MaskIndex) (_ : p ∈ s) : StreetProfile M (smallerProfile N r n p) :=
    hM N r hN hr h₁ n (p.1+p.2)
  exact (hs _ hr h₃ s _ _ hx hy).modulate hr (by linarith)
    (fun p hp => (hx p hp).bump) (fun p hp => (hy p hp).bump) a b

#print axioms ModeStreet.scalar
end Flandrin.Graph
