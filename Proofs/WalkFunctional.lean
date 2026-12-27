module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder

@[expose] public section

/-!
# Unitary transport and norm continuity of a spectral cutoff

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's proof in `walk.tex` (5460dd1c, lines 112-116). We use the real
continuous functional calculus on the original complex Hilbert space.
-/

noncomputable section
namespace Wigner.Walk

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Unitary conjugation of the operator also transports its cutoff. -/
theorem cutoff_transport (U : H ≃ₗᵢ[ℂ] H) (A B : H →L[ℂ] H)
    (he : ∀ f, B (U f) = U (A f)) (ha : IsSelfAdjoint A)
    {ψ : ℝ → ℝ} (hp : Continuous ψ) (f : H) :
    cfc ψ B (U f) = U (cfc ψ A f) := by
  have hb : B = U.conjStarAlgEquiv A := by
    ext g
    obtain ⟨x, rfl⟩ := U.surjective g
    simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, U.symm_apply_apply, he]
  have hc : Continuous U.conjStarAlgEquiv :=
    U.toContinuousLinearEquiv.conjContinuousAlgEquiv.continuous
  rw [hb, ← StarAlgHomClass.map_cfc U.conjStarAlgEquiv ψ A hp.continuousOn hc ha
    (ha.map U.conjStarAlgEquiv), LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    U.symm_apply_apply]

/-- Near each operator `A`, the spectra lie in the closed real interval of
radius `‖A‖ + 1`. Mathlib's `ContinuousOn.cfc` uses uniform approximation
on these compact sets via Stone-Weierstrass. -/
theorem continuous_cutoff {ψ : ℝ → ℝ} (hp : Continuous ψ) :
    ContinuousOn (fun A : H →L[ℂ] H => cfc ψ A) {A | IsSelfAdjoint A} := by
  refine ContinuousOn.cfc (s := fun A : H →L[ℂ] H => Metric.closedBall (0 : ℝ) (‖A‖ + 1))
    ψ (fun _ _ => isCompact_closedBall _ _) continuousOn_id ?_ (fun _ h => h)
    (fun _ _ => hp.continuousOn)
  intro A _
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds A zero_lt_one)]
    with B hB
  apply (spectrum.subset_closedBall_norm B).trans
  apply Metric.closedBall_subset_closedBall
  refine (norm_le_norm_add_norm_sub' B A).trans (add_le_add_right ?_ _)
  simpa [dist_eq_norm] using hB

/-- The expectation of a cutoff valued in `[0, 1]` lies in the same interval
on every unit vector. -/
theorem cutoff_range {A : H →L[ℂ] H} (ha : IsSelfAdjoint A) {ψ : ℝ → ℝ}
    (hp : Continuous ψ) (hn : ∀ s, 0 ≤ ψ s) (hle : ∀ s, ψ s ≤ 1)
    {f : H} (hf : ‖f‖ = 1) :
    (inner ℂ f (cfc ψ A f)).re ∈ Set.Icc (0 : ℝ) 1 := by
  have h₀ := (cfc_nonneg_iff ψ A hp.continuousOn ha).mpr (fun s _ => hn s)
  have h₁ := (cfc_le_one_iff ψ A hp.continuousOn ha).mpr (fun s _ => hle s)
  refine ⟨(ContinuousLinearMap.nonneg_iff_isPositive.mp h₀).re_inner_nonneg_right f, ?_⟩
  have hb := (ContinuousLinearMap.le_def.mp h₁).re_inner_nonneg_right f
  change 0 ≤ (inner ℂ f (f - cfc ψ A f)).re at hb
  simpa [inner_sub_right, inner_self_eq_norm_sq_to_K, hf, sub_nonneg] using hb

#print axioms cutoff_transport
#print axioms continuous_cutoff
#print axioms cutoff_range

end Wigner.Walk
