module
public import SupplementGraphPolarization

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

variable {U : ℝ → Lift d} {t : ℝ}

def StrongAt (U : ℝ → Lift d) (t : ℝ) : Prop :=
  ∀ v, ContinuousAt (fun s => U s v) t

theorem StrongAt.symm (h : StrongAt U t) : StrongAt (fun s => (U s).symm) t := by
  intro v
  apply tendsto_iff_dist_tendsto_zero.mpr
  have he (s : ℝ) : dist ((U s).symm v) ((U t).symm v) =
      dist (U s ((U t).symm v)) (U t ((U t).symm v)) := by
    rw [←(U s).isometry.dist_eq ((U s).symm v),LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply,dist_comm]
  simp_rw [he]
  exact tendsto_iff_dist_tendsto_zero.mp (h _)

theorem StrongAt.vary (h : StrongAt U t) {F : ℝ → PhysicalH d} {v : PhysicalH d}
    {l : Filter ℝ} (hl : l ≤ 𝓝 t) (hf : Tendsto F l (𝓝 v)) :
    Tendsto (fun s => U s (F s)) l (𝓝 (U t v)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hv := (tendsto_iff_dist_tendsto_zero.mp (h v)).mono_left hl
  apply squeeze_zero (fun _ => dist_nonneg) (g := fun s => dist (F s) v + dist (U s v) (U t v))
  · intro s
    exact (dist_triangle _ (U s v) _).trans_eq (by rw [(U s).isometry.dist_eq])
  simpa using (tendsto_iff_dist_tendsto_zero.mp hf).add hv

theorem StrongAt.product (h : StrongAt U t) {F : ℝ → PhysicalH d} {v w : PhysicalH d}
    (hf : HasDerivAt F v t) (hu : HasDerivAt (fun s => U s (F t)) w t) :
    HasDerivAt (fun s => U s (F s)) (U t v + w) t := by
  rw [hasDerivAt_iff_tendsto_slope] at *
  apply ((h.vary nhdsWithin_le_nhds hf).add hu).congr'
  apply Eventually.of_forall
  intro s
  simp only [slope_def_module]
  erw [←Complex.coe_smul,map_smul,Complex.coe_smul,map_sub,←smul_add,sub_add_sub_cancel]

theorem StrongAt.inverse (h : StrongAt U t) {v w : PhysicalH d}
    (hu : HasDerivAt (fun s => U s v) w t) :
    HasDerivAt (fun s => (U s).symm (U t v)) (-(U t).symm w) t := by
  rw [hasDerivAt_iff_tendsto_slope] at hu ⊢
  apply (h.symm.vary nhdsWithin_le_nhds hu).neg.congr'
  apply Eventually.of_forall
  intro s
  simp only [slope_def_module]
  erw [←Complex.coe_smul,map_smul,Complex.coe_smul,map_sub,←smul_neg,neg_sub,
    LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply]

#print axioms StrongAt.product
#print axioms StrongAt.inverse
end Flandrin.Graph
