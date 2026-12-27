module
public import WalkDifference
public import WalkDetection
public import WalkFunctional

@[expose] public section

/-!
# Joint continuity of the physical expectation

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 107-116 at 5460dd1c. Apply the dilation simultaneously to
the probe and the localization operator, then use operator norm continuity.
-/
noncomputable section
namespace Wigner.Walk
open MeasureTheory Real Wigner.Fock Wigner.Strip.Interior
open scoped ContinuousFunctionalCalculus
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def testForm (A : H →L[ℂ] H) (ψ : ℝ → ℝ) (f : H) : ℝ :=
  (inner ℂ f (cfc ψ A f)).re

lemma form_transport (U : H ≃ₗᵢ[ℂ] H) (A B : H →L[ℂ] H)
    (he : ∀ f, B (U f) = U (A f)) (ha : IsSelfAdjoint A)
    {ψ : ℝ → ℝ} (hp : Continuous ψ) (f : H) :
    testForm B ψ (U f) = testForm A ψ f := by
  rw [testForm, cutoff_transport U A B he ha hp, LinearIsometryEquiv.inner_map_map, testForm]

lemma continuous_form {X : Type*} [TopologicalSpace X] {ψ : ℝ → ℝ} (hp : Continuous ψ)
    {A : X → H →L[ℂ] H} (ha : Continuous A) (hs : ∀ p, IsSelfAdjoint (A p))
    {g : X → H} (hg : Continuous g) : Continuous (fun p => testForm (A p) ψ (g p)) := by
  have hc : Continuous (fun p => cfc ψ (A p)) :=
    (continuous_cutoff hp).comp_continuous ha hs
  exact Complex.continuous_re.comp (hg.inner (hc.clm_apply hg))

variable {K : Set ℂ}

def expectation (hk : IsCompact K) (ψ : ℝ → ℝ) (p : ℝ × ℂ) : ℝ :=
  if ht : 0 < p.1 then
    let hh := inv_pos.mpr ht
    testForm (localization hh hk) ψ (probe hh p.2)
  else 0

lemma expectation_at (hk : IsCompact K) (ψ : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (z : ℂ) :
    expectation hk ψ (t,z) =
    testForm (localization (inv_pos.mpr ht) hk) ψ (probe (inv_pos.mpr ht) z) := by
  simp only [expectation, dite_eq_left ht]

lemma expectation_scale (hk : IsCompact K) {ψ : ℝ → ℝ} (hp : Continuous ψ)
    {b : ℝ} (hb : 0 < b) (z : ℂ) :
    expectation hk ψ (b^2,z) =
      testForm (localization one_pos (scaled_compact hk b)) ψ (probe one_pos (b • z)) := by
  have ha : 0 < (1:ℝ)/b^2 := by positivity
  have he := form_transport (waveDilate hb) (localization ha hk)
    (localization one_pos (scaled_compact hk b)) (localization_scale hb one_pos hk)
    (localization_selfAdjoint hk ha) hp (probe ha z)
  rw [probe_scale hb one_pos] at he
  rw [he,
    expectation_at hk ψ (sq_pos_of_pos hb)]
  simp only [one_div]

theorem continuous_expectation (hk : IsCompact K) {ψ : ℝ → ℝ} (hp : Continuous ψ) :
    ContinuousOn (expectation hk ψ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  let g := fun p : ℝ × ℂ => probe one_pos (√p.1 • p.2)
  let A := fun p : ℝ × ℂ => localization one_pos (scaled_compact hk (√p.1))
  have hg : Continuous g := (continuous_probe one_pos).comp
    (continuous_fst.sqrt.smul continuous_snd)
  have ha : Continuous A := (continuous_scaled_localization hk).comp continuous_fst.sqrt
  have h := continuous_form hp ha (fun _ => localization_selfAdjoint _ _) hg
  apply h.continuousOn.congr
  rintro ⟨t,z⟩ ⟨ht,_⟩
  have ht' : 0 < t := ht
  simpa only [sq_sqrt ht'.le] using expectation_scale hk hp (sqrt_pos.mpr ht') z

#print axioms expectation_scale
#print axioms continuous_expectation
end Wigner.Walk
