module
public import WignerOpposingSeparatedLiteralBandOperatorDot

@[expose] public section

/-! Two direct retained-band endpoints, with the actual z slopes
discharged from the intermediate formula and author's high-band
compact derivative theorem. No dyadic accumulation is included. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Wigner.PaperOneTrapasso Set Real MeasureTheory SchwartzMap
open scoped SchwartzMap ContDiff

/-- Exact scalar output of one physical separated-energy row. -/
def SeparatedPhysicalRowBoundDot (e L : ℝ) (j : ℕ)
    (χTube ζ χz χg : ℝ→ℝ) (χroot : SeparatedAmplitudeChartDot→ℝ)
    (q R η n G l u W cap : ℝ) : Prop :=
  ∃ D : FiniteRectKernelDot,
    D.output=separatedEnergyIntervalDot W ∧ D.input=separatedEnergyIntervalDot W ∧
    ‖finiteKernelOperatorDot D‖≤cap ∧
    ∀ f v : 𝓢(ℝ,ℂ),∀ hV : HasCompactSupport (v:ℝ→ℂ),
      inner ℂ (v.toLp 2 volume) (finiteKernelOperatorDot D (f.toLp 2 volume)) =
        separatedOriginalPhysicalBandPairDot e L j χTube ζ χz χg χroot q R η n G l u W
          f (separatedConjugateSchwartzDot v hV)

/-- Actual intermediate τ=z row, P=1, λ=R, μ=Rη. Its scalar
derivative lower bound is now internal, not a row-bound premise. -/
theorem separatedIntermediateUnequal_row_dot
    {e L M τ₀ z₀ g₀ E ρ G l u W : ℝ} (j : ℕ)
    (hL : 0<L) (hτ₀ : 0<τ₀) (hz₀ : 0<z₀) (hg₀ : 0<g₀) (hE : 0<E)
    (hd : 0<separatedSlopeLowerDot τ₀*E/4) (hτ : τ₀≤l)
    (hρ : 0≤ρ) (hρ₁ : ρ≤1/4) (hρ₂ : ρ≤separatedSlopeLowerDot τ₀/2)
    (hG : 0<G) (hMG : M<G) (hW : M<W) (hW0 : 0<W) (hl : z₀≤l) (hlu : l≤u)
    {χTube ζ χz χg : ℝ→ℝ} (hTube : ContDiff ℝ ∞ χTube) (hζ : ContDiff ℝ ∞ ζ)
    (hζ0 : ∀ x,2≤|x| → ζ x=0) (hZ : ContDiff ℝ ∞ χz) (hγ : ContDiff ℝ ∞ χg)
    {χroot : SeparatedAmplitudeChartDot→ℝ} (hχ : ContDiff ℝ ∞ χroot)
    (hχSupp : ∀ p∉separatedCompactChartDot M (shearB e) z₀ g₀ E ρ,χroot p=0) :
    ∃ C δ : ℝ,0≤C ∧ 0<δ ∧ ∀ R η n,0<R → 0<η → 1≤R*η →
      (∀ g∈Icc (-G) G, |η*g|≤min δ (l/4)) →
      SeparatedPhysicalRowBoundDot e L j χTube ζ χz χg χroot 1 R η n G l u W
        (C/(R*η)^2) := by
  let b := shearB e
  have hb : 1≤b := by unfold b shearB; nlinarith [sq_nonneg e]
  obtain ⟨m,δ,hm,hδ,hSlope⟩ := separatedIntermediate_slopes_interface_dot
    (G:=G) hb (hz₀.trans_le hl) hlu
  obtain ⟨C,hC,hRow⟩ := separatedLiteralBandOperator_bound_dot (u:=u) j hL hτ₀ hz₀ hg₀ hE hd
    hρ hρ₁ hρ₂ hG hMG hW hW0 hl hm hTube hζ hζ0 hZ hγ hχ hχSupp
  refine ⟨C,δ,hC,hδ,?_⟩
  intro R η n hR hη hμ hγ'
  have hg (g : ℝ) (hg : g∈Icc (-G) G) : |η*g|≤l/4 :=
    (hγ' g hg).trans (min_le_right _ _)
  have hRad (g : ℝ) (hg' : g∈Icc (-G) G) (z : ℝ) (hz : z∈Icc l u) :
      0<1+b*z^2+2*b*z*(η*g) :=
    (separatedT_lower_dot hb hτ₀ (hτ.trans hz.1) ((hg g hg').trans (by linarith [hz.1]))).2.2
  have hS := hSlope η (fun g hg' => (hγ' g hg').trans (min_le_left _ _)) hRad
  have h := hRow false 1 R η n one_pos hR hη (by simpa using hμ)
    (fun _=>rfl) (by simpa using hτ) (by simpa using hg)
    (by intro g hg z hz hfalse; contradiction) hS
  simpa [SeparatedPhysicalRowBoundDot,separatedBandWeightDot] using h

/-- Actual retained high τ=qz row, z∈[1/2,2], P=q^{-2+j/2},
λ=Rq, μ=Rq²η. Its literal scalar high z chart is supplied by the
author's exact derivative theorem. The manuscript's q²<R and
qη small restrictions are compatible with the compact conditions
shown here. No ordinary U-derivative estimate is assumed. -/
theorem separatedHighUnequal_row_dot
    {e L M τ₀ z₀ g₀ E ρ G W : ℝ} (j : ℕ)
    (hL : 0<L) (hτ₀ : 0<τ₀) (hz₀ : 0<z₀) (hg₀ : 0<g₀) (hE : 0<E)
    (hd : 0<separatedSlopeLowerDot τ₀*E/4)
    (hρ : 0≤ρ) (hρ₁ : ρ≤1/4) (hρ₂ : ρ≤separatedSlopeLowerDot τ₀/2)
    (hG : 0<G) (hMG : M<G) (hW : M<W) (hW0 : 0<W) (hl : z₀≤1/2)
    {χTube ζ χz χg : ℝ→ℝ} (hTube : ContDiff ℝ ∞ χTube) (hζ : ContDiff ℝ ∞ ζ)
    (hζ0 : ∀ x,2≤|x| → ζ x=0) (hZ : ContDiff ℝ ∞ χz) (hγ : ContDiff ℝ ∞ χg)
    {χroot : SeparatedAmplitudeChartDot→ℝ} (hχ : ContDiff ℝ ∞ χroot)
    (hχSupp : ∀ p∉separatedCompactChartDot M (shearB e) z₀ g₀ E ρ,χroot p=0) :
    ∃ C δ : ℝ,0≤C ∧ 0<δ ∧ ∀ q R η n,0<q → 0<R → 0<η → 1≤R*q^2*η →
      τ₀≤q/2 →
      (∀ g∈Icc (-G) G, |η*g|≤q/8) →
      (∀ g∈Icc (-G) G,(1/q,η*g)∈Metric.closedBall (0:ℝ×ℝ) δ) →
      SeparatedPhysicalRowBoundDot e L j χTube ζ χz χg χroot q R η n G (1/2) 2 W
        (C*q^((j:ℝ)/2-2)/(R*q^2*η)^2) := by
  let b := shearB e
  have hb : 1≤b := by unfold b shearB; nlinarith [sq_nonneg e]
  obtain ⟨m,δ,hm,hδ,hSlope⟩ := separatedHigh_slopes_interface_dot (G:=G) hb
  obtain ⟨C,hC,hRow⟩ := separatedLiteralBandOperator_bound_dot (u:=2) j hL hτ₀ hz₀ hg₀ hE hd
    hρ hρ₁ hρ₂ hG hMG hW hW0 hl hm hTube hζ hζ0 hZ hγ hχ hχSupp
  refine ⟨C,δ,hC,hδ,?_⟩
  intro q R η n hq hR hη hμ hτ hγ' hChart
  obtain ⟨hHigh,hS⟩ := hSlope q η hChart
  have h := hRow true q R η n hq hR hη hμ
    (by intro h; contradiction) (by linarith) (fun g hg=>(hγ' g hg).trans (by linarith))
    (fun g hg z hz _ => hHigh g hg z hz) hS
  simpa [SeparatedPhysicalRowBoundDot,separatedBandWeightDot] using h

#print axioms separatedIntermediateUnequal_row_dot
#print axioms separatedHighUnequal_row_dot

end Wigner.Opposing.Tube
