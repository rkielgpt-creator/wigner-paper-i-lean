module
public import ShearSchurOperator
public import ShearKernelDatum

@[expose] public section

/-! # The opposing-shear Gaussian in every dimension -/
noncomputable section
namespace Flandrin.Shear
open MeasureTheory ShearSchur
open scoped ComplexConjugate ComplexInnerProductSpace

variable {b : ℝ} {s : ℂ} {d : ℕ}

def kernelOperator (hb : 0 < b) (hs : 0 < s.re) (t : ℝ) (d : ℕ) :
    PhysicalH d →L[ℂ] PhysicalH d :=
  (kernel_datum hb hs t).operator d

theorem kernelOperator_inner (hb : 0 < b) (hs : 0 < s.re) (t : ℝ)
    (F G : PhysicalH d) :
    ⟪G,kernelOperator hb hs t d F⟫ =
      ∫ x, ∫ y, conj (G x) * tensor d (kernel b s t) x y * F y :=
  (kernel_datum hb hs t).operator_inner F G

theorem kernelOperator_norm (hb : 0 < b) (hs : 0 < s.re) (t : ℝ) (d : ℕ) :
    ‖kernelOperator hb hs t d‖ = (D b s t + 2*Real.sqrt b*s.re) ^ (-(d:ℝ)/2) :=
  (kernel_datum hb hs t).opNorm_inv _ (kernelOperator_inner hb hs t)

#print axioms kernelOperator_inner
#print axioms kernelOperator_norm
end Flandrin.Shear
