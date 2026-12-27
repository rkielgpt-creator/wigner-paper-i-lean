module
public import ShearVacuumInvariance
public import FixedSchwartzTurn
@[expose] public section
noncomputable section
namespace Flandrin.OpposingGlobal.Swap
open Complex MeasureTheory InverseCutoff Graph Filter
open scoped ComplexInnerProductSpace ComplexConjugate Real
variable {d : ℕ}

open FixedCount
open scoped SchwartzMap

/-- Angular Fourier transform on the physical space. -/
def forward (d : ℕ) : PhysicalH d →ₗᵢ[ℂ] PhysicalH d where
  toFun f := star (quarterTurn d (star f))
  map_add' f g := by simp only [conj_add,map_add]
  map_smul' c f := by simp only [conj_scalar,map_smul,Complex.conj_conj,RingHom.id_apply]
  norm_map' f := by
    change ‖star (quarterTurn d (star f))‖ = ‖f‖
    rw [conj_norm,LinearIsometryEquiv.norm_map,conj_norm]

theorem forward_apply (f : PhysicalH d) :
    forward d f = star (quarterTurn d (star f)) := rfl

theorem forward_surjective (d : ℕ) : Function.Surjective (forward d) := by
  intro f
  use star ((quarterTurn d).symm (star f))
  rw [forward_apply,star_star,LinearIsometryEquiv.apply_symm_apply,star_star]

theorem turnConstant_real :
    conj turnConstant = ((Real.sqrt (2*Real.pi)):ℂ) := by
  have he : turnConstant = (Real.sqrt (2*Real.pi):ℂ) := by
    rw [turnConstant,Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity : 0 ≤ 2*Real.pi)]
    push_cast
    congr 1
    ring
  rw [he,Complex.conj_ofReal]

theorem forward_integral (f : 𝓢(Fin d → ℝ,ℂ)) :
    ∀ᵐ x ∂volume, forward d (f.toLp 2 volume) x =
      ((Real.sqrt (2*Real.pi):ℂ)^d)⁻¹ *
      ∫ y : Xspace d, Complex.exp (-(∑ i, I * y i * x i)) * f y := by
  let g := f.postcompCLM (Complex.conjCLE.toContinuousLinearMap)
  have hg : star (f.toLp 2 volume) = g.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (f.toLp 2 volume),
      f.coeFn_toLp (p:=2) (by norm_num) volume,
      g.coeFn_toLp (p:=2) (by norm_num) volume] with x hx hy hz
    rw [hx,hz]
    change conj (f.toLp 2 volume x) = conj (f x)
    rw [hy]
  rw [forward_apply,hg,← turnSchwartz_L2]
  filter_upwards [Lp.coeFn_star ((turnSchwartz d g).toLp 2 volume),
    (turnSchwartz d g).coeFn_toLp (p:=2) (by norm_num) volume] with x hx hy
  rw [hx]
  change conj ((turnSchwartz d g).toLp 2 volume x) = _
  rw [hy,turnSchwartz_integral,map_mul,map_inv₀,map_pow,turnConstant_real,← integral_conj]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  change conj (Complex.exp _ * conj (f y)) = _
  rw [map_mul,Complex.conj_conj,←Complex.exp_conj]
  simp [map_sum, Finset.sum_neg_distrib]

#print axioms forward_integral
#print axioms forward_surjective
end Flandrin.OpposingGlobal.Swap