module
public import OpposingGlobalPhysicalTubeDot
public import Oriented
public import Mathlib.Analysis.InnerProductSpace.Adjoint
@[expose] public section
noncomputable section
namespace Flandrin.OpposingGlobal.Swap
open Complex MeasureTheory InverseCutoff Filter
open scoped ComplexInnerProductSpace ComplexConjugate Real
variable {d : ℕ}

theorem inner_star (f g : PhysicalH d) : ⟪star f,star g⟫ = ⟪g,f⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star f,Lp.coeFn_star g] with x hx hy
  rw [hx,hy]
  change ⟪conj (f x),conj (g x)⟫ = _
  simp [RCLike.inner_apply,mul_comm]

theorem conj_norm (f : PhysicalH d) : ‖star f‖ = ‖f‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (star f)),← Real.sqrt_sq (norm_nonneg f),
    norm_sq_eq_re_inner (𝕜:=ℂ),norm_sq_eq_re_inner (𝕜:=ℂ),inner_star]

theorem conj_add (f g : PhysicalH d) : star (f+g) = star f + star g := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (f+g),Lp.coeFn_add f g,Lp.coeFn_add (star f) (star g),
    Lp.coeFn_star f, Lp.coeFn_star g] with x ha hb hc hd he
  rw [ha,hc,Pi.add_apply,hd,he]
  change conj ((f+g) x) = conj (f x) + conj (g x)
  rw [hb,Pi.add_apply,map_add]

theorem conj_scalar (c : ℂ) (f : PhysicalH d) : star (c • f) = conj c • star f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (c • f),Lp.coeFn_smul c f,
    Lp.coeFn_smul (conj c) (star f),Lp.coeFn_star f] with x ha hb hc hd
  rw [ha,hc,Pi.smul_apply,hd]
  change conj ((c • f) x) = conj c * conj (f x)
  rw [hb]
  exact map_mul _ _ _

theorem conj_wigner (f g : PhysicalH d) (q p : Xspace d) :
    wignerN (star g : PhysicalH d) (star f : PhysicalH d) q p = wignerN f g q (-p) := by
  rw [wigner_reflected_integral,wigner_reflected_integral]
  congr 1
  rw [← (reflect_preserving q).integral_comp
    (MeasurableEquiv.subLeft ((2:ℝ) • q)).measurableEmbedding
    (fun x => packetPhase q (-p) x * f x * conj (g (reflectAt q x)))]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star g,(reflect_preserving q).quasiMeasurePreserving.ae
      (Lp.coeFn_star f)] with x h₁ h₂
  have hp : packetPhase q (-p) (reflectAt q x) = packetPhase q p x := by
    unfold packetPhase
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [reflectAt]
    ring
  rw [hp,show reflectAt q (reflectAt q x) = x by simp [reflectAt]]
  change (star f) (reflectAt q x) = conj (f (reflectAt q x)) at h₂
  change (star g) x = conj (g x) at h₁
  rw [h₁,h₂,Complex.conj_conj]
  ring

#print axioms conj_wigner
#print axioms inner_star
end Flandrin.OpposingGlobal.Swap