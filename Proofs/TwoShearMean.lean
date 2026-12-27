module
public import ShearProductClock
public import TwoWignerTransform
public import QuadricsResponseIntegrable
public import SqueezeNorm

@[expose] public section
namespace Flandrin
open MeasureTheory Complex Finset
noncomputable section
def twoShearMeanF (d:ℕ) (b e:ℝ) (K A:Fin 2→ℝ) (R:ℝ) : ℂ :=
 ∫x:PhaseX d in shearCut b e R,∏i,twoW K A (x i) ∂phaseVolume d
theorem twoShearMean_re (d:ℕ) {b e s:ℝ} (hb:0<b) (he:0<e) (hs:0<s) (K A:Fin 2→ℝ) (hK:∀i,0<K i) (hA:∀i,0<A i) :
 (∫R,twoShearMeanF d b e K A R ∂ProbabilityTheory.expMeasure s).re =
 ∫v:ℝ,cauchyFreq (s*e) v*(squeezeResponse s b (-(2*Real.pi*v)) K A)^d := by
  have H:=shear_product_clock d hb he hs (twoW K A) (twoW_int K A hK hA)
  simp_rw [twoW_transform hs hb _ K A hK hA] at H
  change (∫R,twoShearMeanF d b e K A R ∂ProbabilityTheory.expMeasure s)=_ at H
  rw [H]
  have h: (fun v:ℝ=>(cauchyFreq (s*e) v:ℂ)*(squeezeResponse s b (-(2*Real.pi*v)) K A:ℂ)^d) =
    (fun v:ℝ=>((cauchyFreq (s*e) v*(squeezeResponse s b (-(2*Real.pi*v)) K A)^d:ℝ):ℂ)) := by funext v;push_cast;rfl
  rw [h,integral_complex_ofReal,Complex.ofReal_re]
#print axioms twoShearMean_re
end
end Flandrin