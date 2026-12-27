module
public import ShearVacuumKernel
public import ShearSchurNorm
public import ShearKernelDatum
@[expose] public section

/-! Exact physical Gaussian operator norm and kernel, Supplement (4.1)
and (4.2), for every positive damping parameter. -/
noncomputable section
namespace Flandrin.ShearVacuum
open Complex MeasureTheory Shear ShearSchur
open scoped Real ComplexConjugate ComplexInnerProductSpace
variable {b : ℝ} {s : ℂ}

theorem weyl_kernel (hb : 0 < b) (hs : 0 < s.re) (t : ℝ) {d : ℕ} (F G : PhysicalH d) :
    ⟪G,weyl d hb hs t F⟫ = ∫ x, ∫ y, conj (G x) * tensor d (kernel b s t) x y * F y :=
  kernel_pair hb hs t (kernel_datum hb hs t) F G

theorem weyl_norm (d : ℕ) (hb : 0 < b) (hs : 0 < s.re) (t : ℝ) :
    ‖weyl d hb hs t‖ = (D b s t + 2*Real.sqrt b*s.re)^(-(d:ℝ)/2) :=
  (kernel_datum hb hs t).opNorm_inv _ (weyl_kernel hb hs t)

#print axioms weyl_kernel
#print axioms weyl_norm
end Flandrin.ShearVacuum
