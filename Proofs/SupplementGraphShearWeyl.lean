module
public import SupplementGraphShearMatrix

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix Matrix.Norms.Operator
open InverseCutoff FixedCount

def signedShear (flip : Bool) (ε : ℝ) := if flip then -ε else ε

theorem shearAxis_symmetric (d : ℕ) (ε : ℝ) : (shearAxis d ε).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (shearAxis_positive d ε).isHermitian

theorem shearAxis_symbol (flip : Bool) (ε x y : ℝ) (z : PhaseX d) :
    totalSymbol (mix (shearAxis d (signedShear flip ε)) (shearAxis d (-signedShear flip ε))
      x y) z = dampedShearSymbol (paperB ε) 0 (angularChange ε (point flip x y)).1
          (angularChange ε (point flip x y)).2 z := by
  rw [totalSymbol,phaseFactor,mix,qdot_add,qdot_scale,qdot_scale,shearAxis_eval,
    shearAxis_eval,dampedShearSymbol,angularChange_apply]
  congr 1
  have he : paperB (-ε) = paperB ε := by simp [paperB]
  cases flip <;> simp only [signedShear,point,ite_true,ite_false,Bool.false_eq_true,
    neg_neg,paperQPlus,he] <;> push_cast <;> ring

theorem undamped_mix (flip : Bool) (ε x y : ℝ)
    (hi : good (shearAxis d (signedShear flip ε)) (shearAxis d (-signedShear flip ε)) y x)
    {F G : PhysicalH d} (hF : IsSchwartzWave F) (hG : IsSchwartzWave G) :
    undampedForm ε (point flip x y) F G =
      ⟪G,totalOp (mix (shearAxis d (signedShear flip ε)) (shearAxis d (-signedShear flip ε))
        x y) F⟫ := by
  rw [←total_weyl (mix_symm (shearAxis_symmetric _ _) (shearAxis_symmetric _ _) _ _)
    hi hF hG,undampedForm,weightedForm]
  simp_rw [shearAxis_symbol]

theorem oddLeg_small {R w : ℝ} (hR : 1 ≤ R) (hw : 0 < w) (n j : ℕ)
    {y : ℝ} (hy : oddLeg w R n j y ≠ 0) :
    |y| ≤ 2 * (w/(4*π)) := by
  have hr : 0 < R := by linarith
  have hr' : 0 < w/(4*π) := by positivity
  by_contra! hz
  have hs : 2 * scale (w/(4*π)) j ≤ |y| := by linarith [scale_le hr'.le j]
  apply hy
  rw [oddLeg,partialOdd_formula (by positivity) hr',oddRegular_support hr' _ _ hz.le,
    oddRegular_support (scale_pos hr' j) _ _ hs]
  simp

#print axioms undamped_mix
#print axioms oddLeg_small
end Flandrin.Graph
