module
public import ShearVacuumChange
public import ShearSchurEnvelope
@[expose] public section

/-! Supplement (4.2) for arbitrary physical test vectors. The only
analytic majorant used in this change of variables is the joint L¹
estimate on the integral kernel. -/
noncomputable section
namespace Flandrin.ShearVacuum
open Complex MeasureTheory Shear ShearSchur
open scoped Real ComplexConjugate ComplexInnerProductSpace
variable {b : ℝ} {s : ℂ} {d : ℕ}

theorem entry_measurable (b : ℝ) (s : ℂ) (t : ℝ) {L : ℝ} (h : Datum (kernel b s t) L) (f g : PhysicalH d) :
    Measurable (Function.uncurry (entry b s t f g)) := by
  have hk := h.tensor_cont d
  have hg : Measurable (fun z : Xspace d × Xspace d => conj (g z.1)) :=
    Complex.continuous_conj.measurable.comp ((Lp.stronglyMeasurable g).measurable.comp measurable_fst)
  exact (hg.mul hk.measurable).mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)

theorem kernel_pair (hb : 0 < b) (hs : 0 < s.re) (t : ℝ) {L : ℝ}
    (h : Datum (kernel b s t) L) (f g : PhysicalH d) :
    ⟪g,weyl d hb hs t f⟫ = ∫ x, ∫ y, conj (g x) * tensor d (kernel b s t) x y * f y := by
  rw [position_integral]
  refine reflect_fubini (entry b s t f g) (entry_measurable b s t h f g) ?_
  rw [← Measure.volume_eq_prod]
  exact h.joint_integrable f g

#print axioms kernel_pair
end Flandrin.ShearVacuum
