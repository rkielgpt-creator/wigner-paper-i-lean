module
public import WalkLift
public import WalkTests

@[expose] public section

/-!
# The planar walk theorem for the original compact set
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's setup.tex 30-42 and walk.tex 38-56 at 32b38a93, reusing Account 5's
physical Wigner and localization results.
The inverse certificate and quantitative slack are from walk.tex 149-157.
The two limit cases distinguish a finite supremum from divergence to +∞.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Fock Wigner.Strip.Interior MeasureTheory Real Filter Topology
variable {K : Set ℂ}

/-- Pₙ uses the normalized samples. Every spectral statement uses the original K. -/
theorem original_walk_tests (hk : IsCompact K) (hi : (interior K).Nonempty) :
    let P := geometricTest (walkLaw (isotropicBody hk hi))
    (∀ n : ℕ, 0 < n → 0 < P n) ∧
    (∀ b : ℝ, (∀ s ∈ dilateSpectra hk, s ≤ b) ↔
      ∀ n : ℕ, 0 < n → P n ≤ taylor (2*n^2+1) (n*b)) ∧
    ((∀ s ∈ dilateSpectra hk, s ≤ 1) ↔
      ∀ n : ℕ, 0 < n → P n ≤ taylor (2*n^2+1) n) ∧
    (∀ b : ℝ, (∃ s ∈ dilateSpectra hk, b < s) →
      ∀ᶠ n : ℕ in atTop, taylor (2*n^2+1) (n*b) < P n) ∧
    (BddAbove (dilateSpectra hk) →
      Tendsto (fun n : ℕ => log (P n) / n) atTop (𝓝 (sSup (dilateSpectra hk)))) ∧
    (¬ BddAbove (dilateSpectra hk) →
      Tendsto (fun n : ℕ => log (P n) / n) atTop atTop) := by
  have hc := isotropicBody_compact hk hi
  have hv := isotropicBody_volume hk hi
  have hn := isotropicBody_interior hk hi
  rw [← dilateSpectra_isotropic hk hi]
  exact ⟨fun _ hp => walkTest_pos hc hv hp, walkTest_iff hc hv hn,
    normalized_walk_one hc hv hn, fun _ => walkTest_failure hc hv hn,
    walkTest_limit hc hv hn, walkTest_unbounded hc hv hn⟩

theorem original_walk_certificate (hk : IsCompact K) (hi : (interior K).Nonempty) :
    let L := isotropicBody hk hi
    (BddAbove (dilateSpectra hk) →
      (∀ n : ℕ, 0 < n → log (geometricTest (walkLaw L) n) / n ≤ walkCertificate L n ∧
        walkCertificate L n ≤ sSup (dilateSpectra hk)) ∧
      Tendsto (walkCertificate L) atTop (𝓝 (sSup (dilateSpectra hk)))) ∧
    (¬ BddAbove (dilateSpectra hk) → Tendsto (walkCertificate L) atTop atTop) := by
  have hc := isotropicBody_compact hk hi
  have hv := isotropicBody_volume hk hi
  have hn := isotropicBody_interior hk hi
  rw [← dilateSpectra_isotropic hk hi]
  exact ⟨fun hb => ⟨fun _ hp => walkCertificate_bounds hc hv hb hp,
    walkCertificate_limit hc hv hn hb⟩, walkCertificate_unbounded hc hv hn⟩

theorem original_walk_margin (hk : IsCompact K) (hi : (interior K).Nonempty)
    (hb : ∀ s ∈ dilateSpectra hk, s ≤ 1) {n : ℕ} (hn : 0 < n) :
    0 < (1 - exp (-1)) * (taylor (2*n^2+1) n - taylor (2*n^2+1) (n / √2)) ∧
      (1 - exp (-1)) * (taylor (2*n^2+1) n - taylor (2*n^2+1) (n / √2)) ≤
        taylor (2*n^2+1) n - geometricTest (walkLaw (isotropicBody hk hi)) n := by
  rw [← dilateSpectra_isotropic hk hi, ← allSpectra_eq] at hb
  exact walkTest_margin (isotropicBody_compact hk hi) (isotropicBody_volume hk hi) hb hn

#print axioms original_walk_tests
#print axioms original_walk_certificate
#print axioms original_walk_margin
end Wigner.Walk
