module
public import ShearVacuumEmbedding
@[expose] public section

/-! Supplement (4.4), with any number of extra normalized vacua. In
particular taking n = 4 − d gives the stated reduction at each fixed
frequency before integrating the weighted family. -/
noncomputable section
namespace Flandrin.ShearVacuum
open MeasureTheory Complex
open scoped ComplexInnerProductSpace
variable {b : ℝ} {s : ℂ}

def weyl (d : ℕ) (hb : 0 < b) (hs : 0 < s.re) (t : ℝ) : PhysicalH d →L[ℂ] PhysicalH d :=
  (weighted_weyl (symbol_L1 hb hs t)).exists.choose

theorem pairing (hb : 0 < b) (hs : 0 < s.re) (t : ℝ) {d : ℕ} (f g : PhysicalH d) :
    ⟪g,weyl d hb hs t f⟫ = ∫ x, symbol b s t x * wignerPhase f g x ∂phaseVolume d :=
  ((weighted_weyl (symbol_L1 hb hs t)).exists.choose_spec f g).symm

theorem compression (d n : ℕ) (hb : 0 < b) (hs : 0 < s.re) (t : ℝ) :
    weyl d hb hs t = (embed d n).toContinuousLinearMap.adjoint.comp
      ((determinant b s t ^ ((n:ℂ)/2) • weyl (d+n) hb hs t).comp
        (embed d n).toContinuousLinearMap) := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.comp_apply]
  change _ = ⟪embed d n g, determinant b s t ^ ((n:ℂ)/2) • weyl (d+n) hb hs t (embed d n f)⟫
  rw [inner_smul_right,pairing,pairing,matrix_element]
  rw [show (n:ℂ)/2 = (n:ℂ)*(1/2) by ring,cpow_nat_mul,mul_left_comm,
    ← mul_pow,mul_comm _ (moment _ _ _),moment_root hb hs,one_pow,mul_one]

#print axioms pairing
#print axioms compression
end Flandrin.ShearVacuum
