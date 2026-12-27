module
public import OpposingLowCartesianSum

@[expose] public section

/-! The large-detuning low-frequency estimate as a Cartesian L² operator
norm, with all angular degrees and multiplicities included, after the
actual physical output-shell projection. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open Real Set MeasureTheory Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell
open OpposingCutoff.Small (Four)
open scoped ContDiff Interval Topology

variable {a b c d r u₀ v₀ : ℝ}

theorem literal_cartesian_sum (hp : Panel a b c d r) (e : ℝ) (hu₀ : 0 < u₀) (hv₀ : 0 < v₀) :
    ∃ δ₀ K : ℝ, 0 < δ₀ ∧ 1 ≤ K ∧
      ∀ (j : ℕ) (L c₀ τ₀ : ℝ) (ζ ψτ ψE : ℝ → ℝ) (χ : ℝ → ℂ) (H : VAmplitude),
        16*shearB e ≤ L → 0 < c₀ → c₀ ≤ 1 → 5*c₀ ≤ δ₀ → τ₀ ≤ 1/4 → 2*τ₀ ≤ δ₀ →
        LowPlateauDot ζ → (∀ x, τ₀ < x → ψτ x = 0) →
        ContDiff ℝ ∞ ψτ → ContDiff ℝ ∞ ψE → ContDiff ℝ ∞ χ → ChartMask a b c d H →
        ∃ C : ℝ, 0 ≤ C ∧ ∃ (A : Params → ℕ → Operator ℝ) (T : Params → Operator Four),
          (∀ s, LargeDetuning K s → CartesianBlock (A s) (T s)) ∧
          (∀ s, LargeDetuning K s → ∀ n,
            Represents (literalBand e c₀ L j χ ζ ψτ ψE H s n) (A s n)) ∧
          (∀ s, LargeDetuning K s → ∀ (l : ℕ) (g : TubeAngularL2) (f : Data ℝ),
            ∀ᵐ u ∂volume, 0 < u →
              zonalAction e c₀ L j χ ζ ψτ ψE H s (angularZonalProj l g) f u =
                A s (l+1) f u • angularZonalProj l g) ∧
          ∀ R : ℝ, 1 ≤ R → ∀ I : Finset Triple,
            (∀ p ∈ I, dyadic p.2.2 ≤ 1 ∧ K*dyadic p.2.2 ≤ dyadic p.2.1) →
            ∀ B : ℤ → Operator Four, Left B (outputShell e R u₀ v₀) →
              ‖∑ p ∈ I, cartesianTerm T B (outputShell e R u₀ v₀) R p‖ ≤ C := by
  obtain ⟨k,hk⟩ := outputShell_overlap hu₀ hv₀ e
  obtain ⟨δ₀,K,hd,hK,hu⟩ := literal_energy_blocks hp e
  refine ⟨δ₀,K,hd,hK,?_⟩
  intro j L c₀ τ₀ ζ ψτ ψE χ H hL hc₀ hc₁ hcδ hτ₀ hτδ hζ hτsupp hτ hE hχ hh
  obtain ⟨C,A,ha,hrep⟩ := hu j L c₀ τ₀ ζ ψτ ψE χ H hL hc₀ hc₁ hcδ hτ₀ hτδ hζ hτsupp hτ hE hχ hh
  obtain ⟨T,hT⟩ := ha.cartesian_family
  have hC := ha.bound
  have hr := ratioCost_nonneg
  have hg := gridCost_pos
  obtain ⟨w,_,hw⟩ := exists_nat_pow_near ((one_le_div ha.positive).mpr hp.input)
    (by norm_num : (1:ℝ) < 2)
  have hw' : b ≤ a*2^(w+1) := by
    rw [mul_comm]
    exact (div_lt_iff₀ ha.positive).mp hw |>.le
  have ho : 0 ≤ overlapFactor (w+1) := sqrt_nonneg _
  have hk' : 0 ≤ overlapFactor k := sqrt_nonneg _
  refine ⟨overlapFactor k*C*overlapFactor (w+1)*ratioCost*gridCost,by positivity,
    A,T,hT,fun s hs n => (hrep s hs n).1,?_,?_⟩
  · intro s hs l g f
    exact (hrep s hs (l+1)).1.zonal_action hp hh hs g f
  · intro R hR I hI B hB
    have hd (p : Triple) (h : p ∈ I) :=
      LargeDetuning.of_dyadic hR p (hI p h).1 (hI p h).2
    exact (ha.cartesian_sum hT (hk R (zero_lt_one.trans_le hR)) hB hw' hK
      (zero_lt_one.trans_le hR) I hd)

end Flandrin.OpposingTemporal.Stationary.Low
