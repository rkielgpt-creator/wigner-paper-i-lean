module
public import OpposingLowTripleSum

@[expose] public section

/-! Uniform finite sums of the physical radial harmonic integrals.
This is the first range in §6.8 after output Fourier localization.
It does not estimate the error of inserting that localization. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell
open scoped ContDiff Interval Topology

variable {a b c d r K R : ℝ}

theorem LargeDetuning.of_dyadic (hR : 1 ≤ R) (p : Triple)
    (hr : dyadic p.2.2 ≤ 1) (hin : K*dyadic p.2.2 ≤ dyadic p.2.1) :
    LargeDetuning K (dyadicParams R p) :=
  ⟨hR,dyadic_pos _,dyadic_pos _,by change |(1:ℝ)| ∈ Icc (1/2:ℝ) 2; norm_num,
    dyadic_pos _,hr,hin⟩

theorem literal_physical_sum (hp : Panel a b c d r) (e : ℝ) :
    ∃ δ₀ K : ℝ, 0 < δ₀ ∧ 1 ≤ K ∧
      ∀ (j : ℕ) (L c₀ τ₀ : ℝ) (ζ ψτ ψE : ℝ → ℝ) (χ : ℝ → ℂ) (H : VAmplitude),
        16*shearB e ≤ L → 0 < c₀ → c₀ ≤ 1 → 5*c₀ ≤ δ₀ → τ₀ ≤ 1/4 → 2*τ₀ ≤ δ₀ →
        LowPlateauDot ζ → (∀ x, τ₀ < x → ψτ x = 0) →
        ContDiff ℝ ∞ ψτ → ContDiff ℝ ∞ ψE → ContDiff ℝ ∞ χ → ChartMask a b c d H →
        ∃ M : ℝ, 0 ≤ M ∧ ∃ A : Params → ℕ → Operator ℝ,
          (∀ s, LargeDetuning K s → ∀ n,
            Represents (literalBand e c₀ L j χ ζ ψτ ψE H s n) (A s n) ∧
            (A s n).comp (posOp (energyWindow a b (inputScale s))) = A s n ∧
            (posOp (energyWindow c d s.R)).comp (A s n) = A s n) ∧
          ∀ (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
            [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
            (D : ℝ) (Q : ℤ → Symbol X) (B : ℤ → Operator X)
            (U : ℤ → Data ℝ →L[ℂ] Data X),
            Overlap Q D → Left B Q → (∀ i, ‖U i‖ ≤ 1) →
            ∀ R : ℝ, 1 ≤ R → ∀ (n : ℕ) (I : Finset Triple),
              (∀ p ∈ I, dyadic p.2.2 ≤ 1 ∧ K*dyadic p.2.2 ≤ dyadic p.2.1) →
              ‖∑ p ∈ I, harmonicBlock A B Q U R n p‖ ≤ D*M := by
  obtain ⟨δ₀,K,hd,hK,hu⟩ := literal_energy_blocks hp e
  refine ⟨δ₀,K,hd,hK,?_⟩
  intro j L c₀ τ₀ ζ ψτ ψE χ H hL hc₀ hc₁ hcδ hτ₀ hτδ hζ hτsupp hτ hE hχ hh
  obtain ⟨C,A,ha,hrep⟩ := hu j L c₀ τ₀ ζ ψτ ψE χ H hL hc₀ hc₁ hcδ hτ₀ hτδ hζ hτsupp hτ hE hχ hh
  have hC := ha.bound
  have hr := ratioCost_nonneg
  have hg := gridCost_pos
  obtain ⟨w,_,hw⟩ := exists_nat_pow_near ((one_le_div ha.positive).mpr hp.input)
    (by norm_num : (1:ℝ) < 2)
  have hw' : b ≤ a*2^(w+1) := by
    rw [mul_comm]
    exact (div_lt_iff₀ ha.positive).mp hw |>.le
  have ho : 0 ≤ overlapFactor (w+1) := sqrt_nonneg _
  refine ⟨C*overlapFactor (w+1)*ratioCost*gridCost,by positivity,A,?_,?_⟩
  · intro s hs n
    exact ⟨(hrep s hs n).1,ha.input s hs n,(hrep s hs n).2⟩
  · intro X _ _ _ _ _ D Q B U hQ hB hU R hR n I hf
    have hv (p : Triple) (h : p ∈ I) :=
      LargeDetuning.of_dyadic hR p (hf p h).1 (hf p h).2
    exact (ha.triple_sum hQ hB hU hw' hK (zero_lt_one.trans_le hR) n I hv).trans_eq (by ring)

end Flandrin.OpposingTemporal.Stationary.Low
