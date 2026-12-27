module
public import WignerSupplementSeparatedPhysicalCoeffDot
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
/-! Physical vector Bochner integral to the scalar far coefficient.
Only strong continuity of U(x,y)u on the small square is required,
not global operator-norm continuity. This is a thin join for the
actual finite-cut operator constructed by the local Cauchy seat;
we do not create a competing operator or Schur proof. -/
open Complex MeasureTheory Set
open scoped BigOperators ComplexInnerProductSpace Matrix
noncomputable section
namespace Wigner.SupplementPV
open Flandrin

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]

theorem separatedScaledBox_integrable_dot (F:ℝ→ℝ→E) (a b:ℝ→ℂ)
    {R δ η:ℝ} (hδ:0≤δ) (hη:0≤η) (hsδ:2*δ≤R) (hsη:2*η≤R)
    (ha:ContinuousOn a separatedBumpIntervalDot) (hb:ContinuousOn b separatedBumpIntervalDot)
    (hF:ContinuousOn (fun p:ℝ×ℝ=>F p.1 p.2) (separatedLocalSquareDot R)) :
    Integrable (fun p:ℝ×ℝ=>(a p.1*b p.2) • F (δ*p.1) (η*p.2))
      (separatedBumpMeasureDot.prod separatedBumpMeasureDot) := by
  let I:=separatedBumpIntervalDot
  have hmap : MapsTo (fun p:ℝ×ℝ=>(δ*p.1,η*p.2)) (I×ˢI) (separatedLocalSquareDot R) :=
    fun p hp=>⟨abs_le.mp (separatedScaled_abs_le_dot hδ hsδ hp.1),
      abs_le.mp (separatedScaled_abs_le_dot hη hsη hp.2)⟩
  have hcF : ContinuousOn (fun p:ℝ×ℝ=>F (δ*p.1) (η*p.2)) (I×ˢI) :=
    hF.comp (by fun_prop) hmap
  have hca : ContinuousOn (fun p:ℝ×ℝ=>a p.1) (I×ˢI) :=
    ha.comp continuous_fst.continuousOn (fun _ hp=>hp.1)
  have hcb : ContinuousOn (fun p:ℝ×ℝ=>b p.2) (I×ˢI) :=
    hb.comp continuous_snd.continuousOn (fun _ hp=>hp.2)
  unfold separatedBumpMeasureDot
  rw [Measure.prod_restrict]
  exact ((hca.mul hcb).smul hcF).integrableOn_compact
    (separatedBumpInterval_compact_dot.prod separatedBumpInterval_compact_dot)

theorem separatedScaledBox_clm_dot (F:ℝ→ℝ→E) (a b:ℝ→ℂ) (δ η:ℝ) (L:E→L[ℂ]ℂ)
    (hI:Integrable (fun p:ℝ×ℝ=>(a p.1*b p.2) • F (δ*p.1) (η*p.2))
      (separatedBumpMeasureDot.prod separatedBumpMeasureDot)) :
    L (separatedScaledBoxDot F a b δ η)=separatedScaledBoxDot (fun x y=>L (F x y)) a b δ η := by
  unfold separatedScaledBoxDot separatedWeightedBoxDot
  rw [←L.integral_comp_comm hI]
  simp only [map_smul]

def separatedPhysicalVectorIntegralDot {d:ℕ}
    (U:(ℝ×ℝ)→(PhysicalH d→L[ℂ]PhysicalH d)) (s:Finset (ℕ×ℕ))
    (r:ℝ) (a b:ℕ→ℝ→ℂ) (u:PhysicalH d) : PhysicalH d :=
  ∑ p∈s,separatedScaledBoxDot (fun x y=>U (x,y) u) (a p.1) (b p.2)
    (separatedDyadicScaleDot r p.1) (separatedDyadicScaleDot r p.2)

/-- Exact scalar coefficient equality for an actual finite vector
Bochner integral. A final operator represented by these vector
integrals therefore meets the hphysical input of far, without a
new unrelated continuity or scalar-equality premise. -/
theorem separatedPhysicalVector_pairing_dot {d:ℕ}
    (U:(ℝ×ℝ)→(PhysicalH d→L[ℂ]PhysicalH d)) (s:Finset (ℕ×ℕ))
    (R r:ℝ) (a b:ℕ→ℝ→ℂ) (hr:0≤r) (hrR:2*r≤R)
    (ha:∀ j,ContinuousOn (a j) separatedBumpIntervalDot)
    (hb:∀ k,ContinuousOn (b k) separatedBumpIntervalDot)
    (v u:PhysicalH d)
    (hU:ContinuousOn (fun p:ℝ×ℝ=>U p u) (separatedLocalSquareDot R)) :
    ⟪v,separatedPhysicalVectorIntegralDot U s r a b u⟫=
      separatedFiniteCoefficientDot s r a b (fun p=>⟪v,U p u⟫) := by
  unfold separatedPhysicalVectorIntegralDot separatedFiniteCoefficientDot
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro p _
  have hδ:=separatedDyadicScale_nonneg_dot hr p.1
  have hη:=separatedDyadicScale_nonneg_dot hr p.2
  have hδR:2*separatedDyadicScaleDot r p.1≤R :=
    (mul_le_mul_of_nonneg_left (separatedDyadicScale_le_dot hr p.1) (by norm_num)).trans hrR
  have hηR:2*separatedDyadicScaleDot r p.2≤R :=
    (mul_le_mul_of_nonneg_left (separatedDyadicScale_le_dot hr p.2) (by norm_num)).trans hrR
  have hI:=separatedScaledBox_integrable_dot (fun x y=>U (x,y) u) (a p.1) (b p.2)
    hδ hη hδR hηR (ha p.1) (hb p.2) hU
  exact separatedScaledBox_clm_dot (fun x y=>U (x,y) u) (a p.1) (b p.2)
    (separatedDyadicScaleDot r p.1) (separatedDyadicScaleDot r p.2) (innerSL ℂ v) hI

theorem separatedFiniteOperator_pairing_dot {d:ℕ}
    (U:(ℝ×ℝ)→(PhysicalH d→L[ℂ]PhysicalH d)) (T:PhysicalH d→L[ℂ]PhysicalH d)
    (s:Finset (ℕ×ℕ)) (R r:ℝ) (a b:ℕ→ℝ→ℂ) (hr:0≤r) (hrR:2*r≤R)
    (ha:∀ j,ContinuousOn (a j) separatedBumpIntervalDot)
    (hb:∀ k,ContinuousOn (b k) separatedBumpIntervalDot)
    (hU:∀ u:PhysicalH d,ContinuousOn (fun p:ℝ×ℝ=>U p u) (separatedLocalSquareDot R))
    (hT:∀ u,T u=separatedPhysicalVectorIntegralDot U s r a b u) :
    ∀ v u:PhysicalH d,⟪v,T u⟫=separatedFiniteCoefficientDot s r a b (fun p=>⟪v,U p u⟫) := by
  intro v u
  rw [hT u]
  exact separatedPhysicalVector_pairing_dot U s R r a b hr hrR ha hb v u (hU u)

#print axioms separatedScaledBox_integrable_dot
#print axioms separatedScaledBox_clm_dot
#print axioms separatedPhysicalVector_pairing_dot
#print axioms separatedFiniteOperator_pairing_dot
end Wigner.SupplementPV

