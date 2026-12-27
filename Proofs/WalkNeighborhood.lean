module
public import WalkContinuity

@[expose] public section

/-!
# A common neighborhood for any finite set of test orders
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 151-163 at cfa6ea03.
-/
noncomputable section
namespace Wigner.Walk
open MeasureTheory Real Filter Topology Metric

theorem finite_test_neighborhood {K : Set ℂ} (hk : IsCompact K)
    (hi : (interior K).Nonempty) (hv : Convex ℝ K)
    (hb : ∀ s ∈ dilateSpectra hk, s ≤ 1) (I : Finset ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ S : Set ℂ, ∀ hc : IsCompact S, ∀ hj : (interior S).Nonempty,
      Convex ℝ S → hausdorffDist S K < ε → ∀ m ∈ I, 0 < m →
        geometricTest (walkLaw (isotropicBody hc hj)) m < taylor (2*m^2+1) m := by
  by_contra! hf
  choose S hc hj hw hdist hbad using fun n : ℕ => hf (1 / ((n : ℝ) + 1)) (by positivity)
  have hd : Tendsto (fun n => hausdorffDist (S n) K) atTop (𝓝 0) :=
    squeeze_zero (fun _ => hausdorffDist_nonneg) (fun n => (hdist n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n,hn⟩ := (eventually_finite_tests hk hc hi hj hv hw hd hb I).exists
  obtain ⟨m,hm,hp,h⟩ := hbad n
  exact (hn m hm hp).not_ge h

#print axioms finite_test_neighborhood
end Wigner.Walk
