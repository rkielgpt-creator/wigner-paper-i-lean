module
public import WalkSupport
public import WalkDominant
public import WalkExpOrder
public import WalkGrowth

@[expose] public section

/-!
# Growth of the physical exponential average

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 82-92 and 117-121 at 5460dd1c. The average is over the
same positive scales and uniform centers as in the walk coefficients.
-/
noncomputable section
namespace Wigner.Walk
open MeasureTheory Real Filter Topology Wigner.Fock Wigner.Strip.Interior

variable {K : Set ℂ}

def expResponse (hk : IsCompact K) (x : ℝ) :=
  expectation hk (fun s => exp (x*s))

def expAverage (hk : IsCompact K) (x : ℝ) : ℝ :=
  ∫ p, expResponse hk x p ∂scaleLaw.prod (uniformPoint K)

private theorem form_exp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (ha : IsSelfAdjoint A) (f : H) (x : ℝ) :
    testForm A (fun s => exp (x*s)) f = (inner ℂ f (NormedSpace.exp (x • A) f)).re := by
  rw [testForm, cfc_exp_eq_exp_smul ha]

theorem expResponse_at (hk : IsCompact K) (x : ℝ) {t : ℝ} (ht : 0 < t) (z : ℂ) :
    expResponse hk x (t,z) =
      (inner ℂ (probe (inv_pos.mpr ht) z)
        (NormedSpace.exp (x • localization (inv_pos.mpr ht) hk)
          (probe (inv_pos.mpr ht) z))).re := by
  rw [expResponse, expectation_at hk _ ht, form_exp (localization_selfAdjoint hk _)]
  rfl

theorem expResponse_integrable (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    {x : ℝ} (hx : 0 ≤ x) :
    Integrable (expResponse hk x) (scaleLaw.prod (uniformPoint K)) := by
  apply scalePoint_exp_integrable hK x (continuous_expectation hk (by fun_prop))
  rintro ⟨t,z⟩ ht
  have ht' : 0 < t := ht
  rw [expectation_at hk _ ht']
  exact exp_cutoff_upper (localization_selfAdjoint hk _)
    (fun s hs => (Real.le_norm_self s).trans ((spectrum.norm_le_norm_of_mem hs).trans
      (walk_norm ht' hk hK))) hx (unit_probe _ z)

theorem expAverage_eq (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    {x : ℝ} (hx : 0 ≤ x) :
    expAverage hk x = ∫ t, ∫ z, expResponse hk x (t,z) ∂uniformPoint K ∂scaleLaw := by
  let _ := uniformPoint_prob hK
  exact integral_prod _ (expResponse_integrable hk hK hx)

theorem expAverage_upper (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    (b : ℝ) (hb : ∀ s ∈ allSpectra hk, s ≤ b) (x : ℝ) (hx : 0 ≤ x) :
    expAverage hk x ≤ exp (x*b) := by
  let _ := uniformPoint_prob hK
  let ν := scaleLaw.prod (uniformPoint K)
  have he : (∫ _p, exp (x*b) ∂ν) = exp (x*b) := by simp [ν]
  refine le_trans (integral_mono_ae (expResponse_integrable hk hK hx)
    (integrable_const _) ?_) he.le
  filter_upwards [scalePoint_ae_pos K] with p ht
  rcases p with ⟨t,z⟩
  rw [expResponse, expectation_at hk _ (show 0 < t from ht)]
  exact (Real.le_norm_self _).trans (exp_cutoff_upper (localization_selfAdjoint hk _)
    (fun s hs => hb s ⟨t,ht,hs⟩) hx (unit_probe _ _))

theorem expAverage_lower (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    (hne : (interior K).Nonempty) (r : ℝ) (hr : 0 < r) (hs : ∃ s ∈ allSpectra hk, r < s) :
    ∃ a : ℝ, 0 < a ∧ ∀ x : ℝ, 0 ≤ x → a * exp (x*r) ≤ expAverage hk x := by
  obtain ⟨ψ,hp,_,hsupp,_,hle,hi,hpos⟩ := positive_cutoff_average hk hK hne hr hs
  refine ⟨_, hpos, ?_⟩
  intro x hx
  rw [mul_comm, ← integral_const_mul]
  apply integral_mono_ae (hi.const_mul _) (expResponse_integrable hk hK hx)
  filter_upwards [scalePoint_ae_pos K] with p ht
  rcases p with ⟨t,z⟩
  have ht' : 0 < t := ht
  rw [expResponse, expectation_at hk _ ht', expectation_at hk _ ht']
  exact exp_cutoff_lower (localization_selfAdjoint hk _) hp hle hsupp hx _

theorem expAverage_growth (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    (hne : (interior K).Nonempty) (hs : BddAbove (allSpectra hk)) :
    Tendsto (fun x : ℝ => log (expAverage hk x) / x) atTop (𝓝 (sSup (allSpectra hk))) :=
  log_growth_sSup (allSpectra_upper hk hne) (expAverage_upper hk hK)
    (expAverage_lower hk hK hne) hs

theorem expAverage_unbounded (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    (hne : (interior K).Nonempty) (hs : ¬ BddAbove (allSpectra hk)) :
    Tendsto (fun x : ℝ => log (expAverage hk x) / x) atTop atTop :=
  log_growth_unbounded (expAverage_lower hk hK hne) hs

#print axioms expResponse_at
#print axioms expAverage_eq
#print axioms expAverage_upper
#print axioms expAverage_lower
#print axioms expAverage_growth
#print axioms expAverage_unbounded
end Wigner.Walk
