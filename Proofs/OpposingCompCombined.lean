module
public import OpposingCompCaseTotal
public import OpposingCompPanel
public import OpposingTinyRatioRadial

@[expose] public section

/-! The angular, tiny-ratio, and simultaneous estimates give a single
uniform square bound on the true energy bands with η ≤ Kρ. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {a b c d r K : ℝ}

theorem combined_square (hp : Panel a b c d r) (e : ℝ) (hK : 1 ≤ K) :
    ∃ ε : ℝ, 0 < ε ∧
    ∀ (ι : Type) (f : ι → Params) (H : ι → VAmplitude) (j : ℕ) (L : ℝ) (χ : ℝ → ℂ),
      (∀ i, Shell ε L (f i)) → UniformChartMaskDot a b c d H → ContDiff ℝ ∞ χ →
      (∀ i, (f i).eta ≤ K*(f i).rho) →
      ∃ C : ℝ, 0 ≤ C ∧
      ∀ (M : ℝ) (I : Finset ℤ) (J : Finset Triple) (a₁ c₁ L₁ c₀ : ℝ) (j₁ : ℕ)
        (χ₁ ψ ψE : ℝ → ℝ) (H₀ : VAmplitude),
        0 < M → ChartMask a b c d (actualChart H₀) →
        let G := actualBand e a₁ c₁ L₁ c₀ j₁ χ₁ ψ ψE H₀
        (∀ p ∈ J, let s := dyadicParams M p;
                   p.1 ∈ I ∧ ∃ i, f i = s ∧ ∀ n, G s n = radialBand e j χ (H i) n s) →
        SquarePair I (fun i ℓ v g => scalarFiberPair G M J i (ℓ+1) v (tinyUpper M i g)) C := by
  obtain ⟨ε₁,h₁,hg⟩ := radial_all hp e (zero_le_one.trans hK)
  obtain ⟨ε₂,t,h₂,ht,hd⟩ := TinyRatio.radial_detuning hp e (zero_le_one.trans hK)
  obtain ⟨ε₃,τ,h₃,hτ,hs⟩ := panel_square hp e hK
  let ε := min ε₁ (min ε₂ ε₃)
  refine ⟨ε,lt_min h₁ (lt_min h₂ h₃),?_⟩
  intro ι f H j L χ hf hh hχ hk
  obtain ⟨C,hC,hg'⟩ := hg ι f H j L χ (fun i => (hf i).extend (min_le_left _ _)) hh hχ hk
  obtain ⟨E,hE,hs'⟩ := hs ι f H j L χ
    (fun i => (hf i).extend ((min_le_right _ _).trans (min_le_right _ _))) hh hχ hk
  let t₀ := min t 1
  let ι₀ := {i : ι // (f i).rho ≤ t₀*(f i).q}
  have hh' : UniformChartMaskDot a b c d (fun i : ι₀ => H i.1) := by
    obtain ⟨S,hS,hsub,hzero⟩ := hh.space
    exact ⟨fun i => hh.smooth i.1,⟨S,hS,hsub,fun i => hzero i.1⟩,
      fun i => hh.band i.1,hh.control.pre Subtype.val⟩
  obtain ⟨D,hD,hd'⟩ := hd ι₀ (fun i => f i.1) (fun i => H i.1) j L χ
    (fun i => (hf i.1).extend ((min_le_right _ _).trans (min_le_left _ _))) hh' hχ
    (fun i => ⟨i.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (hf i.1).q.le),hk i.1⟩)
  obtain ⟨w,u,hw⟩ := case_widths (hp.margin.trans hp.left)
    (lt_min ht one_pos) (min_le_right _ _) hτ b K
  refine ⟨combinedCost w u C D E,combinedCost_nonneg _ _ hC hD hE,?_⟩
  intro M I J a₁ c₁ L₁ c₀ j₁ χ₁ ψ ψE H₀ hM hH G hJ
  refine case_total hH hM hw hC hD ?_
  refine ⟨fun p h => (hJ p h).1,?_,?_,?_,?_,?_⟩
  · intro p h
    obtain ⟨i,hi,_⟩ := (hJ p h).2
    have hh := (hf i).rho_le
    rw [hi] at hh
    exact hh
  · intro p h
    obtain ⟨i,hi,_⟩ := (hJ p h).2
    have hh := hk i
    rw [hi] at hh
    exact hh
  · intro p h n hn
    obtain ⟨i,hi,hi'⟩ := (hJ p h).2
    have hbound := hg' i n hn
    rw [hi,← hi' n] at hbound
    exact hbound
  · intro T hT ht' p h n _
    obtain ⟨i,hi,hi'⟩ := (hJ p (hT h)).2
    have hx : (f i).rho ≤ t₀*(f i).q := by rw [hi]; exact ht' p h
    have hbound := hd' ⟨i,hx⟩ n
    dsimp only at hbound
    rw [hi,← hi' n] at hbound
    exact hbound
  · intro T hT ht'
    refine hs' M I T G hM ?_
    intro p h
    exact ⟨(ht' p h).1,(ht' p h).2.1,(ht' p h).2.2,(hJ p (hT h)).2⟩

end Flandrin.OpposingTemporal.Stationary.Low.Comparable
