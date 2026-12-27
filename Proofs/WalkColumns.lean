module
public import WalkCompact
public import WalkMean

@[expose] public section

/-!
# From rectangular Hermite matrix bounds to compact localization

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's setup.tex 13-18 and walk.tex 52-56 at d453a6b7. We use Account 5's
physical Hermite basis and Parseval identity (HermiteBasis), and the
localization operator from WeakAssembly.
-/

noncomputable section
namespace Wigner.Walk
open Wigner.Fock Wigner.Strip.Interior Filter Topology

/-- For each finite collection of columns, let the common set of row
indices exhaust the basis. Parseval gives the sum of squared column norms. -/
theorem localization_of_rectangles {h : ℝ} (hh : 0 < h) {K : Set ℂ} (hk : IsCompact K)
    {C : ℝ} (hs : ∀ s t : Finset ℕ, ∑ i ∈ s, ∑ j ∈ t,
      ‖inner ℂ (hermiteLp hh j) (localization hh hk (hermiteLp hh i))‖ ^ 2 ≤ C) :
    IsCompactOperator (localization hh hk) ∧ ‖localization hh hk‖ ≤ Real.sqrt C := by
  apply compact_norm_of_column_bound (hermiteBasis hh)
  intro s
  rw [hermiteBasis_coe]
  have hlim : Tendsto (fun t : Finset ℕ => ∑ i ∈ s, ∑ j ∈ t,
      ‖inner ℂ (hermiteLp hh j) (localization hh hk (hermiteLp hh i))‖ ^ 2) atTop
      (𝓝 (∑ i ∈ s, ‖localization hh hk (hermiteLp hh i)‖ ^ 2)) :=
    tendsto_finsetSum _ fun i _ => hermite_parseval hh (localization hh hk (hermiteLp hh i))
  exact le_of_tendsto hlim (Eventually.of_forall (hs s))

#print axioms localization_of_rectangles
end Wigner.Walk
