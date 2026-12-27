module
public import WeylMasks
public import WalkDifference

@[expose] public section

/-!
# Hilbert-Schmidt convergence of compact localization masks

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's `setup.tex` 13-18 and `walk.tex` 114-116 at 50318aed. We use Account
5's physical localization and Hermite basis, the team's Weyl isometry and
indicator continuity, and basis independence from the Airy transfer project.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Fock Wigner.Strip.Interior Wigner.Airy Real Filter Topology

variable {h : ℝ} (hh : 0 < h) {K L : Set ℂ}

/-- The squared Hilbert-Schmidt distance is the squared L² distance of
the indicators divided by 2πh, in every orthonormal basis. -/
theorem localization_sub_hsSq {ι : Type*} (e : HilbertBasis ι ℂ WaveSpace)
    (hk : IsCompact K) (hl : IsCompact L) :
    hsSq e (localization hh hk - localization hh hl) =
      ENNReal.ofReal ((2*π*h)⁻¹ * ‖maskVector hk - maskVector hl‖ ^ 2) := by
  rw [hsSq_basis_independent e (hermiteBasis hh),
    ← symbolStar_norm (maskVector hk - maskVector hl)]
  apply hsSq_of_entries hh
  intro i
  rw [star_star, inner_sub_left, mask_entry, mask_entry, ← inner_sub_right]
  rfl

/-- L² convergence of compact indicators gives both Hilbert-Schmidt
and operator norm convergence of the associated localization operators. -/
theorem tendsto_localization_of_maskVector {ι : Type*} {l : Filter ι} {S : ι → Set ℂ}
    (hs : ∀ i, IsCompact (S i)) (hk : IsCompact K)
    (ht : Tendsto (fun i => maskVector (hs i)) l (𝓝 (maskVector hk))) :
    Tendsto (fun i => hsSq (hermiteBasis hh) (localization hh (hs i) - localization hh hk))
      l (𝓝 0) ∧
    Tendsto (fun i => localization hh (hs i)) l (𝓝 (localization hh hk)) := by
  have hd := tendsto_iff_dist_tendsto_zero.mp ht
  simp only [dist_eq_norm] at hd
  have hc := (hd.pow 2).const_mul ((2*π*h)⁻¹)
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hc
  constructor
  · simp only [localization_sub_hsSq]
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hc
  · rw [tendsto_iff_dist_tendsto_zero]
    simp only [dist_eq_norm]
    have hb := hc.sqrt
    rw [Real.sqrt_zero] at hb
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun i => (compact_of_hsSq _ _ (by positivity)
        (localization_sub_hsSq hh (hermiteBasis hh) (hs i) hk)).2) hb

/-- Dilation is continuous at every real scale, including zero, for any
fixed positive Planck parameter and any compact planar mask. -/
theorem scaled_localization_continuity (hk : IsCompact K) :
    (∀ a : ℝ, Tendsto (fun b : ℝ => hsSq (hermiteBasis hh)
      (localization hh (scaled_compact hk b) - localization hh (scaled_compact hk a)))
        (𝓝 a) (𝓝 0)) ∧
    Continuous (fun b : ℝ => localization hh (scaled_compact hk b)) := by
  have hc : Continuous (fun b : ℝ => maskVector (scaled_compact hk b)) :=
    continuous_indicator_scale hk
  have ht (a : ℝ) := tendsto_localization_of_maskVector hh (scaled_compact hk)
    (scaled_compact hk a) (hc.tendsto a)
  exact ⟨fun a => (ht a).1, continuous_iff_continuousAt.mpr fun a => (ht a).2⟩

#print axioms localization_sub_hsSq
#print axioms tendsto_localization_of_maskVector
#print axioms scaled_localization_continuity
end Wigner.Walk
