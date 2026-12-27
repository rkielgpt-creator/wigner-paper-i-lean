module
public import WalkLimit
public import WalkOrder
public import WalkInverse

@[expose] public section

/-!
# Finite tests and inverse Taylor lower bounds

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 38-50 and 139-151 at bbef314e. The compact input is the
already normalized body. No spectral probability law is assumed.
-/
noncomputable section
namespace Wigner.Walk
open MeasureTheory Real Filter Topology

variable {K : Set ℂ}

theorem walkTest_iff (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    (hne : (interior K).Nonempty) (b : ℝ) :
    (∀ s ∈ dilateSpectra hk, s ≤ b) ↔ ∀ n : ℕ, 0 < n →
      geometricTest (walkLaw K) n ≤ taylor (2*n^2+1) (n*b) := by
  constructor
  · intro hb n _
    rw [← allSpectra_eq] at hb
    exact walkTest_upper hk hK hb n
  · intro ht s hs
    by_contra! h
    obtain ⟨n,hn,hfail⟩ := ((eventually_gt_atTop (0:ℕ)).and
      (walkTest_failure hk hK hne ⟨s,hs,h⟩)).exists
    exact hfail.not_ge (ht n hn)

def walkCertificate (K : Set ℂ) (n : ℕ) :=
  taylorInverse (n^2) (geometricTest (walkLaw K) n) / n

theorem walkCertificate_bounds (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    (hs : BddAbove (dilateSpectra hk)) {n : ℕ} (hn : 0 < n) :
    log (geometricTest (walkLaw K) n) / n ≤ walkCertificate K n ∧
      walkCertificate K n ≤ sSup (dilateSpectra hk) := by
  apply certificate_bounds hn (walkTest_pos hk hK hn)
  apply walkTest_upper hk hK
  rw [allSpectra_eq]
  exact fun _ h => le_csSup hs h

theorem walkCertificate_limit (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    (hne : (interior K).Nonempty) (hs : BddAbove (dilateSpectra hk)) :
    Tendsto (walkCertificate K) atTop (𝓝 (sSup (dilateSpectra hk))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (walkTest_limit hk hK hne hs)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn using (walkCertificate_bounds hk hK hs hn).1
  · filter_upwards [eventually_gt_atTop 0] with n hn using (walkCertificate_bounds hk hK hs hn).2

theorem walkCertificate_unbounded (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    (hne : (interior K).Nonempty) (hs : ¬ BddAbove (dilateSpectra hk)) :
    Tendsto (walkCertificate K) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (walkTest_unbounded hk hK hne hs).eventually (eventually_ge_atTop b)] with n hn hb
  exact hb.trans (certificate_lower hn (walkTest_pos hk hK hn))

#print axioms walkTest_iff
#print axioms walkCertificate_limit
#print axioms walkCertificate_unbounded
end Wigner.Walk
