module
public import OpposingCompReduce
public import OpposingAllRhoUniform

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {a b c d r K : ℝ}

/-- Actual energy pairings in the simultaneous regime at all radial
scales. Neither the Fourier nor position windows remain on the input. -/
theorem panel_square (hp : Panel a b c d r) (e : ℝ) (hK : 1 ≤ K) :
    ∃ ε τ : ℝ, 0 < ε ∧ 0 < τ ∧
      ∀ (ι : Type) (f : ι → Params) (H : ι → VAmplitude) (j : ℕ) (L : ℝ) (χ : ℝ → ℂ),
        (∀ i, Shell ε L (f i)) → UniformChartMaskDot a b c d H → ContDiff ℝ ∞ χ →
        (∀ i, (f i).eta ≤ K*(f i).rho) →
        ∃ C, 0 ≤ C ∧ ∀ (M : ℝ) (I : Finset ℤ) (T : Finset Triple) (G : Params → ℕ → ℝ → ℝ → ℂ),
          0 < M → (∀ p ∈ T, let s := dyadicParams M p
            1 ≤ s.M ∧ s.q ≤ τ*s.rho ∧ 2*s.eta ≤ τ*s.rho ∧
              ∃ i, f i = s ∧ ∀ n, G s n = radialBand e j χ (H i) n s) →
          SquarePair I (fun i ℓ v g => scalarFiberPair G M T i (ℓ+1) v g) C := by
  obtain ⟨v,τ,hv,ht,hr⟩ := panel_reduce hp e
  obtain ⟨w,hw,ha⟩ := radial_all hp e (zero_le_one.trans hK)
  refine ⟨min v w,τ,lt_min hv hw,ht,?_⟩
  intro ι f H j L χ hs hh hχ hk
  exact hr ι f H j L χ (fun i => (hs i).extend (min_le_left _ _)) hh hχ
    (ha ι f H j L χ (fun i => (hs i).extend (min_le_right _ _)) hh hχ hk)

#print axioms panel_square

end Flandrin.OpposingTemporal.Stationary.Low.Comparable

