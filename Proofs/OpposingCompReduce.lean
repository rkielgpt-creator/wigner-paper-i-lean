module
public import OpposingCompUncut

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {a b c d r K : ℝ}

theorem panel_reduce (hp : Panel a b c d r) (e : ℝ) :
    ∃ ε τ : ℝ, 0 < ε ∧ 0 < τ ∧
      ∀ (ι : Type) (f : ι → Params) (H : ι → VAmplitude) (j : ℕ) (L : ℝ) (χ : ℝ → ℂ),
        (∀ i, Shell ε L (f i)) → UniformChartMaskDot a b c d H → ContDiff ℝ ∞ χ →
        (∃ U, 0 ≤ U ∧ ∀ i (n : ℕ), 1 ≤ n →
          WholeBound (radialBand e j χ (H i) n (f i)) (U*gain n (f i).kappa*min 1 (√((f i).M)))) →
        ∃ C, 0 ≤ C ∧ ∀ (M : ℝ) (I : Finset ℤ) (T : Finset Triple) (G : Params → ℕ → ℝ → ℝ → ℂ),
          0 < M → (∀ p ∈ T, let s := dyadicParams M p
            1 ≤ s.M ∧ s.q ≤ τ*s.rho ∧ 2*s.eta ≤ τ*s.rho ∧
              ∃ i, f i = s ∧ ∀ n, G s n = radialBand e j χ (H i) n s) →
          SquarePair I (fun i ℓ v g => scalarFiberPair G M T i (ℓ+1) v g) C := by
  obtain ⟨δ,μ,hb⟩ := band_exists (shear_pos e)
  obtain ⟨ε₁,τ₁,hε₁,hτ₁,hl⟩ := Defect.uniform_whole hp e
  obtain ⟨ε₂,τ₂,hε₂,hτ₂,ho⟩ := off_uniform hp e
  let ε := min (min ε₁ ε₂) (min (δ/2) (1/(8*shearB e)))
  have hβ := zero_lt_one.trans_le (shear_pos e)
  have hv : 0 < ε := lt_min (lt_min hε₁ hε₂) (lt_min (half_pos hb.radius) (by positivity))
  have hd : 2*ε ≤ δ := by
    have : ε ≤ δ/2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hε : ε ≤ 1/(8*shearB e) := (min_le_right _ _).trans (min_le_right _ _)

  refine ⟨ε,min τ₁ τ₂,hv,lt_min hτ₁ hτ₂,?_⟩
  intro ι f H j L χ hs hh hχ h
  obtain ⟨U,hU,h₁⟩ := h
  obtain ⟨V,hV,h₂⟩ := hl ι f H j L χ
    (fun i => (hs i).extend ((min_le_left _ _).trans (min_le_left _ _))) hh hχ
  obtain ⟨W,hW,h₃⟩ := ho ι f H j L χ
    (fun i => (hs i).extend ((min_le_left _ _).trans (min_le_right _ _))) hh hχ
  have hC : 0 ≤ common e a b U V W := by unfold common; positivity
  obtain ⟨w,u,hw,hd',hu⟩ := widths hp e
  refine ⟨_,totalCost_nonneg hC w u,?_⟩
  intro M I T G hM ht
  refine estimated_square hp hM hC hw hd' hu (fun p hp => (ht p hp).1) I ?_
  intro p hp' n hn
  obtain ⟨hm,hq,hη,i,he,hg⟩ := ht p hp'
  have hi := hs i
  have hor := h₁ i n hn
  have hlo := h₂ i
  have hfr := h₃ i
  rw [he] at hi hor hlo hfr
  have hu₁ := mul_le_mul_of_nonneg_right (min_le_left τ₁ τ₂) hi.rho.le
  have hu₂ := mul_le_mul_of_nonneg_right (min_le_right τ₁ τ₂) hi.rho.le
  rw [hg n]
  exact radial_estimate hp hb hd hε hi hm (hh.chartMask i) hχ hn hU hV hW hor
    (hlo (hq.trans hu₁) (hη.trans hu₁) n) (fun k => hfr (hη.trans hu₂) p.1 k rfl n)

end Flandrin.OpposingTemporal.Stationary.Low.Comparable

