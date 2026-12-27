module
public import WignerParity

@[expose] public section

/-!
# Unitary dilation on the physical wave space

OUR-ADAPTATION by Ryan Kielhorn's Lean team of the bounded planar team's
`setup.tex` 33-41 and `walk.tex` 112-116 at d453a6b7. We follow the
representative and null-set method of Account 5's WignerParity.
-/

noncomputable section
namespace Wigner.Walk
open Wigner.Fock MeasureTheory

variable {b : ℝ}

private theorem div_quasiMeasurePreserving (hb : 0 < b) :
    QuasiMeasurePreserving (fun x : ℝ => x / b) volume volume := by
  simpa only [smul_eq_mul, inv_mul_eq_div] using
    Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hb.ne')

/-- A change of representative on a null set remains valid after dilation. -/
theorem ae_div (hb : 0 < b) {P : ℝ → Prop} (hp : ∀ᵐ x, P x) :
    ∀ᵐ x, P (x / b) :=
  (div_quasiMeasurePreserving hb).ae hp

theorem dilated_memLp (hb : 0 < b) (f : WaveSpace) :
    MemLp (fun x : ℝ => (Real.sqrt b : ℂ)⁻¹ * f (x / b)) 2 := by
  have hf := Lp.memLp f
  apply MemLp.const_mul
  apply (memLp_two_iff_integrable_sq_norm
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving (div_quasiMeasurePreserving hb))).mpr
  exact ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).comp_div hb.ne'

def dilated (hb : 0 < b) (f : WaveSpace) : WaveSpace :=
  (dilated_memLp hb f).toLp _

private theorem dilated_ae (hb : 0 < b) (f : WaveSpace) :
    ∀ᵐ x : ℝ, dilated hb f x = (Real.sqrt b : ℂ)⁻¹ * f (x / b) :=
  (dilated_memLp hb f).coeFn_toLp

theorem dilated_inv (hb : 0 < b) (f : WaveSpace) :
    dilated hb (dilated (inv_pos.mpr hb) f) = f := by
  apply Lp.ext
  filter_upwards [dilated_ae hb (dilated (inv_pos.mpr hb) f),
    ae_div hb (dilated_ae (inv_pos.mpr hb) f)] with x hx hy
  rw [hx, hy, div_inv_eq_mul, div_mul_cancel₀ _ hb.ne', Real.sqrt_inv,
    Complex.ofReal_inv, inv_inv, inv_mul_cancel_left₀
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hb).ne')]

private theorem dilated_inner (hb : 0 < b) (f g : WaveSpace) :
    inner ℂ (dilated hb f) (dilated hb g) = inner ℂ f g := by
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ x : ℝ, (b : ℂ)⁻¹ * inner ℂ (f (x / b)) (g (x / b)) := by
      apply integral_congr_ae
      filter_upwards [dilated_ae hb f, dilated_ae hb g] with x hx hy
      rw [hx, hy, RCLike.inner_apply, RCLike.inner_apply, map_mul, map_inv₀,
        Complex.conj_ofReal, mul_mul_mul_comm, ← sq, inv_pow,
        ← Complex.ofReal_pow, Real.sq_sqrt hb.le]
    _ = _ := by
      rw [integral_const_mul, Measure.integral_comp_div (fun x => inner ℂ (f x) (g x)) b,
        abs_of_pos hb, Complex.real_smul, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hb.ne')]

/-- The unitary `U_b` with inverse `U_{1/b}`. -/
def waveDilate (hb : 0 < b) : WaveSpace ≃ₗᵢ[ℂ] WaveSpace where
  toFun := dilated hb
  invFun := dilated (inv_pos.mpr hb)
  left_inv f := by simpa only [inv_inv] using dilated_inv (inv_pos.mpr hb) f
  right_inv := dilated_inv hb
  map_add' f g := by
    apply Lp.ext
    filter_upwards [dilated_ae hb (f+g), dilated_ae hb f, dilated_ae hb g,
      Lp.coeFn_add (dilated hb f) (dilated hb g), ae_div hb (Lp.coeFn_add f g)]
      with x hx hf hg ha hd
    rw [hx, ha, Pi.add_apply, hf, hg, hd, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [dilated_ae hb (c • f), dilated_ae hb f,
      Lp.coeFn_smul c (dilated hb f), ae_div hb (Lp.coeFn_smul c f)] with x hx hf hs hd
    rw [hx, RingHom.id_apply, hs, Pi.smul_apply, hf, hd, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, mul_left_comm]
  norm_map' f := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ)]
    congr 2
    exact dilated_inner hb f f

theorem waveDilate_ae (hb : 0 < b) (f : WaveSpace) :
    ∀ᵐ x : ℝ, waveDilate hb f x = (Real.sqrt b : ℂ)⁻¹ * f (x / b) :=
  dilated_ae hb f

#print axioms ae_div
#print axioms waveDilate
#print axioms waveDilate_ae
end Wigner.Walk
