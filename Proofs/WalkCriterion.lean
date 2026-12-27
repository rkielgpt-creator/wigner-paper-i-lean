module
public import WalkEdge
public import WalkLaplace

@[expose] public section

/-!
# The countable test on joint spectral and geometric laws

Theorem 7.1 of the bounded planar working manuscript, after the operator steps.
The walk distribution may vary with the order. Only the scale marginal,
the scale bound, the geometric signs and the oscillatory moment identity
are used. No estimate on the upper spectral edge is required.
-/

noncomputable section
open MeasureTheory Filter Finset Real
open scoped Topology

namespace Wigner.Walk

/-- The two coordinates are squared endpoint distance and signed area. -/
def geometricTest (ν : ℕ → Measure (ℝ × ℝ)) (n : ℕ) : ℝ :=
  ∑ k ∈ range (2*n^2+2), (n : ℝ)^k * ∫ z, walkValue k z.1 z.2 ∂ν k

/-- For use with the scaled, averaged spectral measure of the coherent probes.
The physical identification of this joint law and its moments is separate. -/
theorem geometric_criterion {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {T Y : Ω → ℝ}
    (ht : MeasurePreserving T ρ scaleLaw) (hy : AEMeasurable Y ρ)
    (hdom : ∀ᵐ ω ∂ρ, Y ω ^ 2 ≤ T ω / 2)
    (ν : ℕ → Measure (ℝ × ℝ)) [∀ k, IsProbabilityMeasure (ν k)]
    (hx : ∀ k, ∀ᵐ z ∂ν k, 0 ≤ z.1) (hs : ∀ᵐ z ∂ν 1, z.2 = 0)
    (hm : ∀ k : ℕ, (∫ ω, Y ω ^ k ∂ρ) =
      ∫ t, ∫ z, walkKernel k z.1 z.2 t ∂ν k ∂scaleLaw) :
    (∀ n : ℕ, 0 < n → 0 < geometricTest ν n) ∧
    (∀ b : ℝ, (∀ᵐ ω ∂ρ, Y ω ≤ b) ↔
      ∀ n : ℕ, 0 < n → geometricTest ν n ≤ taylor (2*n^2+1) (n*b)) ∧
    (∀ b : ℝ, (¬ ∀ᵐ ω ∂ρ, Y ω ≤ b) →
      ∀ᶠ n : ℕ in atTop, taylor (2*n^2+1) (n*b) < geometricTest ν n) ∧
    (∀ M : ℝ, IsLeast {b : ℝ | ∀ᵐ ω ∂ρ, Y ω ≤ b} M →
      Tendsto (fun n : ℕ => log (geometricTest ν n) / n) atTop (𝓝 M)) ∧
    ((∀ b : ℝ, ¬ ∀ᵐ ω ∂ρ, Y ω ≤ b) →
      Tendsto (fun n : ℕ => log (geometricTest ν n) / n) atTop atTop) := by
  have : IsProbabilityMeasure (ρ.map Y) := (Measure.isProbabilityMeasure_map_iff hy).mpr inferInstance
  have h := momentBound_of_scale ht hy hdom
  have hc (k : ℕ) : coefficient (ρ.map Y) k = ∫ z, walkValue k z.1 z.2 ∂ν k := by
    apply coefficient_eq_walk k measurable_fst measurable_snd (hx k)
    rw [integral_map hy (by fun_prop)]
    exact hm k
  have hstat : geometricTest ν = statistic (ρ.map Y) := by
    funext n
    simp only [geometricTest, statistic, hc]
  have hmean : 0 ≤ ∫ x, x ∂ρ.map Y := by
    have hp := first_walk_pos measurable_fst measurable_snd (hx 1) hs
    rw [← hc 1] at hp
    simpa [coefficient] using hp.le
  have heq (b : ℝ) : (∀ᵐ ω ∂ρ, Y ω ≤ b) ↔ (∀ᵐ x ∂ρ.map Y, x ≤ b) := by
    exact (ae_map_iff hy measurableSet_Iic).symm
  rw [hstat]
  refine ⟨fun _ hn => h.statistic_pos hn hmean, fun b => (heq b).trans (h.tests_iff hmean b),
    fun b hb => h.eventual_failure hmean (mt (heq b).mpr hb), ?_,
    fun hu => h.log_limit_unbounded hmean (fun b => mt (heq b).mpr (hu b))⟩
  intro M hM
  exact h.log_limit hmean ⟨(heq M).mp hM.1, fun b hb => hM.2 ((heq b).mpr hb)⟩

#print axioms geometric_criterion

end Wigner.Walk
