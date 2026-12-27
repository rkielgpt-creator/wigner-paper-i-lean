module
public import WalkConjugacy
public import WalkScaleSplit
public import WalkRates
public import WalkChirp
public import WalkElimination
public import WalkFourier

@[expose] public section

/-!
# Transport at every positive Planck scale and the dilation spectrum
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's setup.tex 30-42 and walk.tex 38-56 at 32b38a93, reusing Account 5's
physical Wigner and localization results.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Fock Wigner.Strip.Interior MeasureTheory Real Filter Topology
variable {K : Set ℂ}

theorem implements_linear (A : ℂ ≃ₗ[ℝ] ℂ) (hd : LinearMap.det A.toLinearMap = 1) :
    Implements A :=
  implements_of_generators implements_chirp implements_quarter implements_squeeze A hd

theorem spectrum_one (A : ℂ ≃ₗ[ℝ] ℂ) (hd : LinearMap.det A.toLinearMap = 1)
    (b : ℂ) (hk : IsCompact K) :
    spectrum ℝ (localization one_pos (affine_compact hk A b)) =
      spectrum ℝ (localization one_pos hk) := by
  obtain ⟨U,hu⟩ := (implements_linear A hd).affine hd b hk (affine_compact hk A b)
  exact spectrum_unitary U _ _ hu

private theorem loc_eq {S T : Set ℂ} {a b : ℝ} {ha : 0 < a} {hb : 0 < b}
    {hs : IsCompact S} {ht : IsCompact T} (h : a = b) (e : S = T) :
    localization ha hs = localization hb ht := by subst b T; rfl

theorem spectrum_affine (A : ℂ ≃ₗ[ℝ] ℂ)
    (hd : LinearMap.det A.toLinearMap = 1) (b : ℂ) (hk : IsCompact K)
    {h : ℝ} (hh : 0 < h) :
    spectrum ℝ (localization hh (affine_compact hk A b)) =
      spectrum ℝ (localization hh hk) := by
  let r := √(h⁻¹)
  have hr : 0 < r := sqrt_pos.mpr (inv_pos.mpr hh)
  have he : 1 / r^2 = h := by rw [sq_sqrt (inv_pos.mpr hh).le, one_div, inv_inv]
  have hs {S : Set ℂ} (hc : IsCompact S) :
      spectrum ℝ (localization one_pos (scaled_compact hc r)) =
        spectrum ℝ (localization hh hc) := by
    rw [spectrum_scale hr one_pos hc, loc_eq (hb := hh) (ht := hc) he rfl]
  rw [← hs (affine_compact hk A b), ← hs hk]
  have heq : (fun z : ℂ => r • z) '' ((fun z => A z + b) '' K) =
      (fun z => A z + r • b) '' ((fun z : ℂ => r • z) '' K) := by
    simp only [Set.image_image, smul_add, map_smul]
  convert spectrum_one A hd (r • b) (scaled_compact hk r) using 2
  exact loc_eq rfl heq

theorem dilateSpectra_isotropic (hk : IsCompact K) (hi : (interior K).Nonempty) :
    dilateSpectra (isotropicBody_compact hk hi) = dilateSpectra hk := by
  obtain ⟨t,A,ht,hd,hs⟩ := isotropic_split hk hi
  have he (R : ℝ) :
      spectrum ℝ (localization one_pos (scaled_compact (isotropicBody_compact hk hi) R)) =
        spectrum ℝ (localization one_pos (scaled_compact hk (R*t))) := by
    obtain ⟨b,hb⟩ := hs R
    convert spectrum_one A hd b (scaled_compact hk (R*t)) using 2
    exact loc_eq rfl hb
  ext s
  constructor
  · rintro ⟨R,hR,hs⟩
    exact ⟨R*t, mul_pos hR ht, (he R) ▸ hs⟩
  · rintro ⟨R,hR,hs⟩
    refine ⟨R/t, div_pos hR ht, ?_⟩
    rw [he, div_mul_cancel₀ _ ht.ne']
    exact hs

#print axioms implements_linear
#print axioms spectrum_affine
#print axioms dilateSpectra_isotropic
end Wigner.Walk
