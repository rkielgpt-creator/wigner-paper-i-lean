module
public import ShearVacuumConjugation
@[expose] public section
noncomputable section
namespace Flandrin.OpposingGlobal.Swap
open Complex MeasureTheory InverseCutoff Filter
open scoped ComplexInnerProductSpace ComplexConjugate Real
variable {d : ℕ}

structure Cutoff (d : ℕ) where
  fn : Xspace d → ℝ
  meas : Measurable fn
  bound : ∀ x, |fn x| ≤ 1

namespace Cutoff
variable (w : Cutoff d)
theorem point_bound (f : PhysicalH d) (x : Xspace d) :
    ‖(w.fn x:ℂ) * f x‖ ≤ ‖f x‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (w.bound x)

theorem mem (f : PhysicalH d) : MemLp (fun x => (w.fn x:ℂ) * f x) 2 volume := by
  apply (Lp.memLp f).mono
  · exact ((Complex.measurable_ofReal.comp w.meas).mul
      (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable
  exact Eventually.of_forall (w.point_bound f)

def act (f : PhysicalH d) : PhysicalH d := (w.mem f).toLp _

theorem act_ae (f : PhysicalH d) : ∀ᵐ x ∂volume, act w f x = (w.fn x:ℂ) * f x :=
  (w.mem f).coeFn_toLp

theorem act_norm (f : PhysicalH d) : ‖w.act f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [w.act_ae f] with x hx
  rw [hx]
  exact w.point_bound f x

def position : PhysOp d :=
  LinearMap.mkContinuous
    ({ toFun := w.act
       map_add' := by
         intro f g
         apply Lp.ext
         filter_upwards [w.act_ae (f+g),w.act_ae f,w.act_ae g,Lp.coeFn_add f g,
           Lp.coeFn_add (w.act f) (w.act g)] with x ha hb hc hd he
         rw [ha,he,hd,Pi.add_apply,Pi.add_apply,hb,hc,mul_add]
       map_smul' := by
         intro c f
         apply Lp.ext
         filter_upwards [w.act_ae (c • f),w.act_ae f,Lp.coeFn_smul c f,
           Lp.coeFn_smul c (w.act f)] with x ha hb hc hd
         rw [RingHom.id_apply,ha,hc,hd,Pi.smul_apply,Pi.smul_apply,hb,smul_eq_mul,smul_eq_mul]
         ring } : PhysicalH d →ₗ[ℂ] PhysicalH d)
    1 (by intro f; rw [one_mul]; exact w.act_norm f)

theorem position_ae (f : PhysicalH d) : ∀ᵐ x ∂volume, w.position f x = (w.fn x:ℂ) * f x :=
  w.act_ae f

theorem position_norm : ‖w.position‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  exact w.act_norm f

theorem position_adjoint : w.position.adjoint = w.position := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [w.position_ae f,w.position_ae g] with x hx hy
  rw [hx,hy]
  simp only [RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

end Cutoff
#print axioms Cutoff.position_ae
#print axioms Cutoff.position_norm
#print axioms Cutoff.position_adjoint
end Flandrin.OpposingGlobal.Swap