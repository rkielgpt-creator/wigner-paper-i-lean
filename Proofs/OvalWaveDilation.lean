module
public import WeakAssembly

@[expose] public section

/-! Unitary one-dimensional dilation on the physical L² space.
The convention is D_R f(x) = √R f(Rx) for positive R. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate

variable {R : ℝ} (hR : 0 < R)

include hR in
theorem dilation_memLp (f : WaveSpace) :
    MemLp (fun x : ℝ => (√R : ℂ) * f (R*x)) 2 := by
  have hm : MemLp f 2 (Measure.map (fun x : ℝ => R • x) volume) := by
    rw [Measure.map_addHaar_smul volume hR.ne']
    exact (Lp.memLp f).smul_measure ENNReal.ofReal_ne_top
  exact (hm.comp_of_map (measurable_const_smul R).aemeasurable).const_mul _

def dilateLp (f : WaveSpace) : WaveSpace := (dilation_memLp hR f).toLp _

private theorem dilateLp_ae (f : WaveSpace) :
    ⇑(dilateLp hR f) =ᵐ[volume] fun x => (√R : ℂ) * f (R*x) :=
  (dilation_memLp hR f).coeFn_toLp

include hR in
private theorem scale_ae {f g : ℝ → ℂ} (he : f =ᵐ[volume] g) :
    ∀ᵐ x : ℝ, f (R*x) = g (R*x) :=
  (Measure.quasiMeasurePreserving_smul volume hR.ne').ae_eq_comp he

private theorem dilateLp_inner (g f : WaveSpace) :
    inner ℂ (dilateLp hR g) (dilateLp hR f) = inner ℂ g f := by
  let H := fun x => inner ℂ (g x) (f x)
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ x : ℝ, (R : ℂ) * H (R*x) := by
      apply integral_congr_ae
      filter_upwards [dilateLp_ae hR g, dilateLp_ae hR f] with x hg hf
      rw [hg,hf,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
      unfold H
      rw [RCLike.inner_apply, mul_mul_mul_comm, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt hR.le]
    _ = _ := by
      rw [integral_const_mul, Measure.integral_comp_mul_left H R,
        abs_of_pos (inv_pos.mpr hR), Complex.real_smul, ← mul_assoc,
        ← Complex.ofReal_mul, mul_inv_cancel₀ hR.ne', Complex.ofReal_one, one_mul]

def dilateIsometry : WaveSpace →ₗᵢ[ℂ] WaveSpace where
  toFun := dilateLp hR
  map_add' f g := by
    apply Lp.ext
    filter_upwards [dilateLp_ae hR (f+g),dilateLp_ae hR f,dilateLp_ae hR g,
      Lp.coeFn_add (dilateLp hR f) (dilateLp hR g),scale_ae hR (Lp.coeFn_add f g)]
      with x hx hf hg he hs
    rw [hx,he,Pi.add_apply,hf,hg,hs,Pi.add_apply,mul_add]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [dilateLp_ae hR (a • f),dilateLp_ae hR f,
      Lp.coeFn_smul a (dilateLp hR f),scale_ae hR (Lp.coeFn_smul a f)] with x hx hf he hs
    rw [hx,RingHom.id_apply,he,Pi.smul_apply,hf,hs,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      mul_left_comm]
  norm_map' f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ]
    exact congrArg (fun z : ℂ => z.re) (dilateLp_inner hR f f)

theorem dilate_surjective : Function.Surjective (dilateIsometry hR) := by
  intro f
  refine ⟨dilateLp (inv_pos.mpr hR) f, ?_⟩
  apply Lp.ext
  filter_upwards [dilateLp_ae hR (dilateLp (inv_pos.mpr hR) f),
    scale_ae hR (dilateLp_ae (inv_pos.mpr hR) f)] with x hx he
  change dilateLp hR _ x = _
  rw [hx,he,inv_mul_cancel_left₀ hR.ne',Real.sqrt_inv,← mul_assoc,← Complex.ofReal_mul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hR).ne', Complex.ofReal_one, one_mul]

/-- Unitary dilation from the unit-scale wave space to the semiclassical one. -/
def waveDilation : WaveSpace ≃ₗᵢ[ℂ] WaveSpace :=
  LinearIsometryEquiv.ofSurjective (dilateIsometry hR) (dilate_surjective hR)

theorem waveDilation_ae (f : WaveSpace) :
    ⇑(waveDilation hR f) =ᵐ[volume] fun x => (√R : ℂ) * f (R*x) :=
  dilateLp_ae hR f

#print axioms waveDilation
#print axioms waveDilation_ae
end Wigner.Fock
