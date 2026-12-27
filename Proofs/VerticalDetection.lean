module
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import GaussianWindow
public import WalkModulation
public import WalkCutoff
public import LocalizationSymmetry
public import WeylMasks

@[expose] public section

/-!
# Detection on a vertical segment by Gaussian Fourier uniqueness
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of walk.tex 93-105 at
50318aed. The cancellation step follows WalkWindow and Account 5's
HermiteBasis. The analytic continuation uses the windowed transform itself.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Fock Wigner.Strip.Interior MeasureTheory FourierTransform Filter Topology

private theorem interval_unique {h : ℝ} (hh : 0 < h) {f : WaveSpace} {a b : ℝ} (hab : a < b)
    (hz : ∀ ξ ∈ Set.Ioo a b, 𝓕 (fun x : ℝ => f x * hermite h 0 x) ξ = 0) : f = 0 := by
  obtain ⟨F,hF,hreal⟩ := gaussian_fourier_entire hh f
  obtain ⟨t, hat, htb⟩ := exists_between hab
  have hcast : Tendsto Complex.ofReal (𝓝[≠] t) (𝓝[≠] (t : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun _ hx he => hx (Complex.ofReal_injective he))
  have hzero : F = fun _ => 0 := by
    apply hF.eq_of_frequently_eq analyticOnNhd_const (z₀ := (t : ℂ))
    apply hcast.frequently
    apply Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hat htb)] with ξ hξ
    rw [hreal, hz ξ hξ]
  have hfull : 𝓕 (fun x : ℝ => f x * hermite h 0 x) = 0 := by
    funext ξ
    rw [← hreal, hzero, Pi.zero_apply]
  have hi := (Lp.memLp f).integrable_mul (hermite_memLp hh 0)
  have h₂ : MemLp (fun x => f x * hermite h 0 x) 2 := by
    apply (((Lp.memLp f).norm).mul_const (Real.sqrt (Real.sqrt (Real.pi*h)))⁻¹).mono'
      hi.aestronglyMeasurable
    filter_upwards with x
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_left (hermite_zero_bound h x hh) (norm_nonneg _)
  have hvan := fourier_unique_L1_L2 hi h₂ hfull
  apply Lp.ext
  apply EventuallyEq.trans _ (Lp.coeFn_zero ℂ 2 volume).symm
  filter_upwards [hvan] with x hx
  exact (mul_eq_zero.mp hx).resolve_right (hermite_zero_ne hh x)

theorem vertical_visible {h : ℝ} (hh : 0 < h) {u : WaveSpace} (hu : u ≠ 0)
    (c : ℂ) {a b : ℝ} (hab : a < b) :
    ∃ ξ ∈ Set.Ioo a b, inner ℂ (probe hh (c + vertical h ξ)) u ≠ 0 := by
  by_contra! hall
  have he : disp h (-c) u = 0 := interval_unique hh hab
    (fun ξ hξ => vertical_zero hh u c ξ (hall ξ hξ))
  exact hu ((disp h (-c)).injective (he.trans (map_zero _).symm))

open scoped ContinuousFunctionalCalculus
private abbrev real_cfc {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : ContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint :=
  inferInstance

local instance : ContinuousFunctionalCalculus ℝ (WaveSpace →L[ℂ] WaveSpace) IsSelfAdjoint :=
  real_cfc

/-- A single choice of eigenvector and cutoff works on every vertical interval. -/
theorem vertical_detects {K : Set ℂ} (hk : IsCompact K) {h : ℝ} (hh : 0 < h)
    {r : ℝ} (hr : 0 < r) (hrA : r < sSup (spectrum ℝ (localization hh hk))) :
    ∃ (μ : ℝ) (u : WaveSpace) (ψ : ℝ → ℝ), r < μ ∧ ‖u‖ = 1 ∧
      localization hh hk u = μ • u ∧ ψ μ = 1 ∧ Continuous ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Set.Ioi r ∧ (∀ s, 0 ≤ ψ s) ∧ (∀ s, ψ s ≤ 1) ∧
      ∀ (c : ℂ) (a b : ℝ), a < b → ∃ ξ ∈ Set.Ioo a b,
        let g := probe hh (c + vertical h ξ)
        inner ℂ g u ≠ 0 ∧ 0 < (inner ℂ g (cfc ψ (localization hh hk) g)).re := by
  have hc := (compact_of_hsSq _ _ (by positivity) (localization_hsSq hh hk)).1
  obtain ⟨μ,hμ,u,hu,he⟩ := exists_unit_eigenvector_above hc hr hrA
  obtain ⟨ψ,hψ,hcomp,hsupp,hn,hle,hfix⟩ := exists_edge_cutoff hμ
  refine ⟨μ,u,ψ,hμ,hu,he,hfix,hψ,hcomp,hsupp,hn,hle,?_⟩
  intro c a b hab
  obtain ⟨ξ,hξ,hz⟩ := vertical_visible hh
    (norm_ne_zero_iff.mp (hu ▸ one_ne_zero : ‖u‖ ≠ 0)) c hab
  exact ⟨ξ,hξ,hz,cfc_cutoff_pos (localization_selfAdjoint hk hh) he hz hψ hn hfix⟩

#print axioms vertical_visible
#print axioms vertical_detects
end Wigner.Walk
