module
public import PositiveStrip
public import WalkRates

@[expose] public section

/-!
# The disk bound at every dilation

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 161-164 at cfa6ea03. We apply the positive strip theorem,
which uses Account 5's physical spectral gap, to the constant radius one.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Strip.Interior Wigner.Strip.Chord Metric

private theorem radialBody_one :
    radialBody (fun _ => 1) = closedBall (0 : ℂ) 1 := by
  refine Set.Subset.antisymm ?_ (closedBall_subset_radialBody one_pos (fun _ => le_rfl))
  rintro z ⟨θ, u, hu, rfl⟩
  simpa [polarPoint, norm_mul, abs_of_nonneg hu.1] using hu.2

/-- Each positive dilation of the closed unit disk has real spectrum bounded above by one. -/
theorem disk_cap (hc : IsCompact (closedBall (0 : ℂ) 1)) :
    ∀ s ∈ dilateSpectra hc, s ≤ 1 := by
  obtain ⟨ε, hε, d, hd, _, hstrip⟩ := positive_strip (lt_add_one _)
  obtain ⟨_, _, _, _, _, _, hk, hspec⟩ :=
    hstrip (fun _ => 1) (fun _ _ => rfl) (by fun_prop) (fun _ => rfl)
      (fun _ _ => by simpa using hε.le)
  revert hc
  rw [← radialBody_one]
  rintro hc s ⟨b, hb, hsb⟩
  rw [spectrum_scale hb one_pos hc] at hsb
  have hh : 0 < 1 / b^2 := by positivity
  have hgap := (hspec hh).2.2.2
  exact (le_csSup (spectrum.isCompact ℝ _).bddAbove hsb).trans
    (hgap.trans (sub_le_self _ (hd _ hh).le))

#print axioms disk_cap
end Wigner.Walk
