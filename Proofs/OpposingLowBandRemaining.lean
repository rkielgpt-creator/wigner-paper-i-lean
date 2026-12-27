module
public import OpposingLowBandDirect

@[expose] public section

/-! Remove the full range (Mq)²ρ³ ≤ 1 and also those larger scales
on which the detuning is sufficiently small for the direct estimate. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff

def RemainingComparableSquare (e δ K L c₀ l : ℝ) (j : ℕ)
    (ψE χ : ℝ → ℝ) (H : VAmplitude) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ M : ℝ, 1 ≤ M → ∀ I : Finset ℤ,
    (∀ i ∈ I, 1 ≤ M*dyadic i ∧ dyadic i ≤ 4*l) →
    ∀ J : Finset Triple, (∀ p ∈ J, p.1 ∈ I ∧ 2*dyadic p.2.1 ≤ δ ∧
      dyadic p.2.2 ≤ 1 ∧ dyadic p.2.1 < K*dyadic p.2.2 ∧
      1 < bandScale (dyadicParams M p) ∧
      (2*K)*detuneWeight (bandScale (dyadicParams M p)) < bandMass (dyadicParams M p)) →
      let ψ := fun τ => retainedCut (τ/l)
      SquarePair I (fun i ℓ v f =>
        scalarFiberPair (actualBand e (1/2) l L c₀ j χ ψ ψE H) M J i (ℓ+1) v (tinyUpper M i f)) B

variable {a b c d r e M C K δ L c₀ l : ℝ} {j : ℕ} {H : VAmplitude}
variable {χ ψE : ℝ → ℝ}

theorem comparable_square_of_remaining
    (hp : Panel a b c d r) (hh : ChartMask a b c d (actualChart H))
    (he : 0 < e) (hj : j ≤ 2) (hχ : Continuous χ) (hE : Continuous ψE)
    (hs : tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e)))
    (hc : 0 < c₀) (hc' : c₀ ≤ 1/24) (hl : l ≤ 1/16) (hK : 0 ≤ K)
    (h : RemainingComparableSquare e δ K L c₀ l j ψE χ H) :
    ComparableSquare e δ K L c₀ l j ψE χ H := by
  obtain ⟨B,hB,hb⟩ := h
  obtain ⟨C,hC,hcst⟩ := actual_direct_square hp hh he hj hχ hE hs hc hc' hl
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hK) L
  refine ⟨C+B,add_nonneg hC hB,?_⟩
  intro M hM I hI J hJ ψ
  let P := fun p : Triple => bandMass (dyadicParams M p) ≤
    (2*K) * detuneWeight (bandScale (dyadicParams M p))
  have ht := hcst M hM I (fun i hi => (hI i hi).2) (J.filter P) (by
    intro p hp
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hp
    exact ⟨(hJ p hm).1,(hJ p hm).2.2.1,hp⟩)
  have hr := hb M hM I hI (J.filter (fun p => ¬ P p)) (by
    intro p hp
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hi,hδ,hρ,hη⟩ := hJ p hm
    refine ⟨hi,hδ,hρ,hη,lt_of_not_ge ?_,lt_of_not_ge hp⟩
    exact fun hle => hp (light_band_mass (p:=dyadicParams M p) hK (dyadic_pos _).le hη.le hle))
  refine (ht.add hr).congr ?_
  intro i hi ℓ v f
  exact (sub_eq_iff_eq_add'.mp (scalarFiberPair_filter _ _ _ _ _ _ _ P)).symm

end Flandrin.OpposingTemporal.Stationary.Low
