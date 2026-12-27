module
public import OpposingLowZonalAction
public import OpposingLowSphericalLift
public import OpposingRetainedShells

@[expose] public section

/-! The η ≥ Kρ sum in Cartesian output coordinates, on each radial
input times a spherical harmonic. The exact physical Q is used here.
The bound is uniform over the degree and the unit angular vector. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open Real Set MeasureTheory Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell
open OpposingCutoff.Small
open scoped ContDiff Interval Topology

variable {a b c d r u₀ v₀ : ℝ}

theorem cartesianLift_ae (g : TubeAngularL2) (f : Data ℝ) :
    ∀ᵐ x : Four, cartesianLift g f x = sphericalLift g f (tubeEuclideanCoordinates.symm x) := by
  have hm := tubeEuclideanCoordinates.symm.measurePreserving
  have he := hm.quasiMeasurePreserving.ae (sphericalData_ae g f)
  exact (Lp.coeFn_compMeasurePreserving (sphericalData g f) hm).trans he

theorem cartesianLift_projected (l : ℕ) (g : TubeAngularL2) (hg : ‖g‖ ≤ 1) :
    ‖cartesianLift (angularZonalProj l g)‖ ≤ 1 := by
  have hb := angularZonalProj_bessel {l} g
  rw [Finset.sum_singleton] at hb
  exact (cartesianLift_norm _).trans ((le_of_sq_le_sq hb (norm_nonneg _)).trans hg)

/-- Here R denotes the dilation parameter (called M in the physical
cutoff operators). The only remaining left factor B is a commuting
contraction. There is no hypothesis on the original radial integrals. -/
theorem literal_zonal_sum (hp : Panel a b c d r) (e : ℝ) (hu₀ : 0 < u₀) (hv₀ : 0 < v₀) :
    ∃ δ₀ K : ℝ, 0 < δ₀ ∧ 1 ≤ K ∧
      ∀ (j : ℕ) (L c₀ τ₀ : ℝ) (ζ ψτ ψE : ℝ → ℝ) (χ : ℝ → ℂ) (H : VAmplitude),
        16*shearB e ≤ L → 0 < c₀ → c₀ ≤ 1 → 5*c₀ ≤ δ₀ → τ₀ ≤ 1/4 → 2*τ₀ ≤ δ₀ →
        LowPlateauDot ζ → (∀ x, τ₀ < x → ψτ x = 0) →
        ContDiff ℝ ∞ ψτ → ContDiff ℝ ∞ ψE → ContDiff ℝ ∞ χ → ChartMask a b c d H →
        ∃ C : ℝ, 0 ≤ C ∧ ∃ A : Params → ℕ → Operator ℝ,
          (∀ s, LargeDetuning K s → ∀ (l : ℕ) (g : TubeAngularL2) (f : Data ℝ),
            ∀ᵐ u ∂volume, 0 < u →
              zonalAction e c₀ L j χ ζ ψτ ψE H s (angularZonalProj l g) f u =
                A s (l+1) f u • angularZonalProj l g) ∧
          ∀ R : ℝ, 1 ≤ R → ∀ (l : ℕ) (g : TubeAngularL2), ‖g‖ ≤ 1 →
            ∀ (I : Finset Triple),
            (∀ p ∈ I, dyadic p.2.2 ≤ 1 ∧ K*dyadic p.2.2 ≤ dyadic p.2.1) →
            ∀ B : ℤ → Operator Four, Left B (outputShell e R u₀ v₀) →
              ‖∑ p ∈ I, harmonicBlock A B (outputShell e R u₀ v₀)
                (fun _ => cartesianLift (angularZonalProj l g)) R (l+1) p‖ ≤ C := by
  obtain ⟨δ₀,K,hd,hK,hu⟩ := literal_physical_sum hp e
  obtain ⟨w,hw⟩ := outputShell_overlap hu₀ hv₀ e
  refine ⟨δ₀,K,hd,hK,?_⟩
  intro j L c₀ τ₀ ζ ψτ ψE χ H hL hc₀ hc₁ hcδ hτ₀ hτδ hζ hτsupp hτ hE hχ hh
  obtain ⟨M,hM,A,hA,hsum⟩ := hu j L c₀ τ₀ ζ ψτ ψE χ H hL hc₀ hc₁ hcδ hτ₀ hτδ hζ hτsupp hτ hE hχ hh
  refine ⟨overlapFactor w*M,mul_nonneg (sqrt_nonneg _) hM,A,?_,?_⟩
  · intro s hs l g f
    exact (hA s hs (l+1)).1.zonal_action hp hh hs g f
  · intro R hR l g hg I hI B hB
    exact hsum Four _ _ B (fun _ => cartesianLift (angularZonalProj l g))
      (hw R (zero_lt_one.trans_le hR)) hB (fun _ => cartesianLift_projected l g hg)
      R hR (l+1) I hI

end Flandrin.OpposingTemporal.Stationary.Low
