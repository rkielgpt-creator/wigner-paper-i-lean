module
public import WignerOpposingSeparatedBandKernelFubiniDot

@[expose] public section

/-! Literal separated unequal-energy part of §6.6. A single
uniform constant bounds the actual radial L² operator in each
retained intermediate/high band by P*mu^{-2}. This does not claim
the other energy regimes or the author's subsequent dyadic sum. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Wigner.PaperOneTrapasso Set Real Complex MeasureTheory SchwartzMap
open scoped SchwartzMap ComplexConjugate ContDiff

/-- A genuine finite-box operator with the original physical
pairing. The only retained hypotheses are stated scalar cutoff and
z-chart conditions, discharged by the corresponding branches. -/
theorem separatedLiteralBandOperator_bound_dot
    {e L M τ₀ z₀ g₀ E ρ G l u W m : ℝ} (j : ℕ)
    (hL : 0<L) (hτ₀ : 0<τ₀) (hz₀ : 0<z₀) (hg₀ : 0<g₀) (hE : 0<E)
    (hd : 0<separatedSlopeLowerDot τ₀*E/4)
    (hρ : 0≤ρ) (hρ₁ : ρ≤1/4) (hρ₂ : ρ≤separatedSlopeLowerDot τ₀/2)
    (hG : 0<G) (hMG : M<G) (hW : M<W) (hW0 : 0<W) (hl : z₀≤l) (hm : 0<m)
    {χTube ζ χz χg : ℝ→ℝ} (hTube : ContDiff ℝ ∞ χTube) (hζ : ContDiff ℝ ∞ ζ)
    (hζ0 : ∀ x,2≤|x| → ζ x=0) (hZ : ContDiff ℝ ∞ χz) (hγ : ContDiff ℝ ∞ χg)
    {χroot : SeparatedAmplitudeChartDot→ℝ} (hχ : ContDiff ℝ ∞ χroot)
    (hχSupp : ∀ p∉separatedCompactChartDot M (shearB e) z₀ g₀ E ρ,χroot p=0) :
    ∃ C : ℝ,0≤C ∧ ∀ (high : Bool) (q R η n : ℝ),
      0<q → 0<R → 0<η → 1≤R*q^2*η →
      (high=false → q=1) → τ₀≤q*l →
      (∀ g∈Icc (-G) G, |η*g|≤q*l/4) →
      (∀ g∈Icc (-G) G,∀ z∈Icc l u,
        high=true → (((1/q,η*g),z):BandPoint)∈normalizedDomain (shearB e)) →
      SeparatedBandSlopesDot high (shearB e) q η l u G m →
      ∃ D : FiniteRectKernelDot,
        D.output=separatedEnergyIntervalDot W ∧ D.input=separatedEnergyIntervalDot W ∧
        ‖finiteKernelOperatorDot D‖ ≤ C*separatedBandWeightDot high q j/(R*q^2*η)^2 ∧
        ∀ f v : 𝓢(ℝ,ℂ),∀ hV : HasCompactSupport (v:ℝ→ℂ),
          inner ℂ (v.toLp 2 volume) (finiteKernelOperatorDot D (f.toLp 2 volume)) =
            separatedOriginalPhysicalBandPairDot e L j χTube ζ χz χg χroot q R η n G l u W
              f (separatedConjugateSchwartzDot v hV) := by
  let b := shearB e
  have hb : 1≤b := by unfold b shearB; nlinarith [sq_nonneg e]
  let K := separatedCompactChartDot M b z₀ g₀ E ρ
  have hK := separatedCompactChart_compact_dot M b z₀ g₀ E ρ
  obtain ⟨B,H,hB,hH,hBEq,hSupp,hHEq,hNeg⟩ :=
    separatedLiteralAmplitude_global_dot (e:=e) (M:=M) (E:=E) hz₀ hg₀ hρ hρ₁ j hTube hζ hζ0 hZ hγ hχ hχSupp
  obtain ⟨C,hC,hPair⟩ := separatedPhysicalBand_pair_bound_dot hb hτ₀ hz₀ hE hd hρ hρ₂
    hG hMG hW hW0 hl hm hB hH hSupp hNeg
  refine ⟨C,hC,?_⟩
  intro high q R η n hq hR hη hμ hInter hτ hγ' hHigh hSlope
  let k := (1/R)/η
  let D := separatedBandFiniteKernelDot hB.continuous hH.continuous high b q R η k n G l u W j hK hSupp
  let C₁ := C*separatedBandWeightDot high q j/(R*q^2*η)^2
  have hC₁ : 0≤C₁ := by
    unfold C₁
    exact div_nonneg
      (mul_nonneg hC (separatedBandWeight_nonneg_dot high hq j)) (sq_nonneg _)
  have hEq (f v : 𝓢(ℝ,ℂ)) (hV : HasCompactSupport (v:ℝ→ℂ)) :
      schurPairDot volume volume D.K f v =
        separatedPhysicalBandPairDot B H high b q R η k n G l u W j
          f (separatedConjugateSchwartzDot v hV) :=
    separatedBandKernel_pair_eq_dot hB.continuous hH.continuous high b q R η k n G l u W j hK hSupp f v hV
  refine ⟨D,rfl,rfl,?_,?_⟩
  · apply separatedFiniteKernel_norm_of_interior_test_dot D W C₁ hC₁ rfl rfl
    intro f v fC vC fS vS
    have hvc := separatedConjugateSchwartz_support_dot v vC
    rw [hEq f v vC]
    have hh := hPair high q R η k n j hq hR hμ hInter hτ hγ' hHigh hSlope f
      (separatedConjugateSchwartzDot v vC) fC hvc.1 fS (hvc.2.symm ▸ vS)
    have hEn : (∫ x,‖separatedConjugateSchwartzDot v vC x‖^2)=(∫ x,‖v x‖^2) := by
      apply integral_congr_ae
      filter_upwards with x
      exact congrArg (fun r : ℝ=>r^2) (Complex.norm_conj (v x))
    rw [hEn] at hh
    exact hh
  · intro f v hV
    rw [separatedFiniteKernel_pair_representatives_dot D _ _ f v
      (f.coeFn_toLp two_ne_zero volume) (v.coeFn_toLp two_ne_zero volume),hEq f v hV]
    have hRad (g : ℝ) (hg : g∈Icc (-G) G) (z : ℝ) (hz : z∈Icc l u) :
        0<1+b*(q*z)^2+2*b*(q*z)*(η*g) := by
      have hτ' := hτ.trans (mul_le_mul_of_nonneg_left hz.1 hq.le)
      have hγ'' := (hγ' g hg).trans (by
        linarith [mul_le_mul_of_nonneg_left hz.1 hq.le] : q*l/4≤q*z/4)
      exact (separatedT_lower_dot hb hτ₀ hτ' hγ'').2.2
    exact (separatedOriginalPhysicalBandPair_eq_dot j hL hz₀ hg₀ hq hR hη (hz₀.trans_le hl)
      χTube ζ χz χg χroot hχSupp hBEq hHEq high hInter hRad f
        (separatedConjugateSchwartzDot v hV)).symm

#print axioms separatedLiteralBandOperator_bound_dot

end Wigner.Opposing.Tube
