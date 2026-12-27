module
public import OpposingExtEndpoint
public import OpposingLowCroppedTruncated

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff

/-- The remaining estimate is one square bound, taken after removing
the tiny input. Bands crossing the input threshold are allowed. -/
def LowSquareBounds (e δ s T K L c₀ l : ℝ) (j : ℕ)
    (ψE χ : ℝ → ℝ) (H : VAmplitude) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ M : ℝ, 1 ≤ M → ∀ I : Finset ℤ,
    (∀ i ∈ I, 1 ≤ M*dyadic i ∧ dyadic i ≤ 4*l) →
    ∃ J : Finset Triple,
      (∀ p ∈ J, p.1 ∈ I ∧ 2*dyadic p.2.1 ≤ δ) ∧
      (∀ p ∈ J, dyadic p.2.2 ≤ 1 ∧ K*dyadic p.2.2 ≤ dyadic p.2.1) ∧
      let ψ := fun τ => retainedCut (τ/l)
      let m := fun i => actualShell e M (1/2) l L c₀ ψ (dyadic i)
      SquarePair I (fun i ℓ v f =>
        retainedLowPair e M (dyadic i) s T 1 j χ (m i) ℓ (v:Data ℝ) (tinyUpper M i f:Data ℝ) -
        scalarFiberPair (actualBand e (1/2) l L c₀ j χ ψ ψE H) M J i (ℓ+1) v (tinyUpper M i f)) B

variable {a b c d r e δ μ A₀ a₀ R₀ s T d₀ u₀ v₀ : ℝ}

theorem retained_relative_low_from_square (w : RetainedWindows e δ μ A₀ a₀ R₀ s T d₀ u₀ v₀)
    (he : 0 < e) (hp : Panel a b c d r) :
    ∃ c₁ K : ℝ, 0 < c₁ ∧ c₁ ≤ 1/24 ∧ 1 ≤ K ∧
      ∀ (j : ℕ) (L c₀ l : ℝ) (ψE χ : ℝ → ℝ) (H : VAmplitude),
        j ≤ 2 → 16*shearB e ≤ L → 0 < c₀ → c₀ ≤ c₁ →
        0 < l → 4*shearB e*l ≤ c₀ →
        ContDiff ℝ ∞ ψE → ContDiff ℝ ∞ χ → (∀ x, χ x ∈ Icc (0:ℝ) 1) →
        tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e)) →
        ChartMask a b c d (actualChart H) →
        LowSquareBounds e δ s T K L c₀ l j ψE χ H →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, ∀ hM : 1 ≤ M,
          ‖block 4 e (one_div_pos.mpr (zero_lt_one.trans_le hM)) M j χ
            (retainedRelativeLow e M l L c₀)‖ ≤ C := by
  obtain ⟨δ₀,K,hd,hK,hu⟩ := retained_relative_low_truncated_unrestricted w he hp
  obtain ⟨ε,hε,hε',hext'⟩ := Ext.exterior_summable w
  have hd₀ := w.large.threshold
  refine ⟨min ε (min (δ₀/5) (d₀/3)),K,lt_min hε (lt_min (by positivity) (by positivity)),
    (min_le_left _ _).trans hε',hK,?_⟩
  intro j L c₀ l ψE χ H hj hL hc hu' hl hsmall hE hχ hχu hχs hh hres
  have hcε := hu'.trans (min_le_left _ _)
  have hc' := hcε.trans hε'
  have hδ : 5*c₀ ≤ δ₀ := by
    linarith only [hu'.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have hcd : 3*c₀ ≤ d₀ := by
    linarith only [hu'.trans ((min_le_right _ _).trans (min_le_right _ _))]
  have hb := shearB_one_le e
  have hlc : 4*l ≤ c₀ := by nlinarith
  have hl' : l ≤ 1/16 := by linarith
  have hlδ : 4*l ≤ δ₀ := by linarith
  have hld : 4*l ≤ d₀ := by linarith
  obtain ⟨C,hC,k,hr⟩ := hu j L c₀ l ψE χ H hj hL hc hc' hδ hcd hl hl' hlδ hld hE hχ hχu hχs hh
  obtain ⟨E,hE',hext⟩ := hext' (L:=L) he (by linarith) hc hcε hsmall hl' hj hχ hχs
  obtain ⟨B,hB,hb⟩ := hres
  have hk : 0 ≤ overlapFactor k := Real.sqrt_nonneg _
  refine ⟨C+2*(overlapFactor k*B+E),by positivity,?_⟩
  intro M hM
  have hm := zero_lt_one.trans_le hM
  obtain ⟨I,hI,hi⟩ := hr M hm hM
  obtain ⟨J,hJ,hj',herr⟩ := hb M hM I hI
  exact (hi J hJ hj' B herr).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hext M hm hM I hI)) (by norm_num)))

end Flandrin.OpposingTemporal.Stationary.Low
