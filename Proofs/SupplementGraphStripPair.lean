module
public import SupplementGraphShearWeyl

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open Set FixedCount InverseCutoff
open scoped Matrix Matrix.Norms.Operator
variable {P Q : Mat d} {r δ : ℝ} {π : Mat d → Lift d} {κ : ℝ → ℂ}

theorem StripData.axis_formula (h : StripData P Q π δ r) (x y : ℝ) (hy : |y| ≤ r) :
    good P Q y x ∧ physical (mix P Q x y) =
      (chartLift (stripCurve P Q (axisParameter x) y)).trans (physical (x • P)) := by
  obtain ⟨hu,ha,hx⟩ := axis_param x
  have he := (h.window _ hu y hy).2.2.2.2.1 ha
  rwa [hx] at he

theorem StripData.integrable (h : StripData P Q π δ r)
    (hp : P.PosDef) (hq : Q.IsSymm) (x : ℝ)
    (hκ : Integrable κ) (hs : Function.support κ ⊆ Icc (-r) r) (v : PhysicalH d) :
    Integrable (fun y => κ y • totalOp (mix P Q x y) v) := by
  obtain ⟨hu,ha,hx⟩ := axis_param x
  have hi := strip_integrable hκ hs v (fun y hy => (h.window _ hu y hy).2.2.2.1) (h.orbit hu v)
  have ht := (physical (x • P)).toLinearIsometry.toContinuousLinearMap.integrable_comp hi
  apply (ht.smul ((factor (x • P):ℂ)⁻¹)).congr
  filter_upwards with y
  change (factor (x • P):ℂ)⁻¹ • physical (x • P)
    (stripKernel P Q (axisParameter x) κ y • stripOrbit P Q (axisParameter x) v y) = _
  by_cases hy : κ y = 0
  · simp [stripKernel,hy]
  rw [strip_total hp hq ha hx v (h.axis_formula x y (abs_le.mpr (hs hy))).2,
    smul_comm (κ y),stripKernel,mul_smul]
  simp only [map_smul]

theorem strip_pair {flip : Bool} {ε : ℝ}
    (h : StripData (shearAxis d (signedShear flip ε)) (shearAxis d (-signedShear flip ε)) π δ r)
    (x : ℝ) (hκ : Integrable κ) (hs : Function.support κ ⊆ Icc (-r) r)
    {F G : PhysicalH d} (hF : IsSchwartzWave F) (hG : IsSchwartzWave G) :
    sliceForm flip ε F G κ x = ⟪G,∫ y, κ y • totalOp (mix
      (shearAxis d (signedShear flip ε)) (shearAxis d (-signedShear flip ε)) x y) F⟫ := by
  have hi := h.integrable (shearAxis_positive _ _) (shearAxis_symmetric _ _) x hκ hs F
  refine Eq.trans ?_ ((innerSL ℂ G).integral_comp_comm hi)
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : κ y = 0
  · simp [hy]
  rw [innerSL_apply_apply,inner_smul_right,undamped_mix flip ε x y
    (h.axis_formula x y (abs_le.mpr (hs hy))).1 hF hG]

#print axioms strip_pair
end Flandrin.Graph
