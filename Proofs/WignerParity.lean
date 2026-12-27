module
public import HermiteRotation

@[expose] public section

/-!
# Modulated reflection and the physical Wigner pairing on complex L²

A change of variables rewrites the oscillatory integral as a pairing with
an involutive norm-preserving complex-linear map. Null-set invariance and
integrability are explicit.
-/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Set Topology
open scoped ComplexConjugate

def parityWave (h q p : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  conj (oscillation h p (2*(x-q))) * g (2*q-x)

theorem parityWave_norm (h q p : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    ‖parityWave h q p g x‖ = ‖g (2*q-x)‖ := by
  rw [parityWave, norm_mul, RCLike.norm_conj, oscillation_norm, one_mul]

theorem parityWave_memLp (h q p : ℝ) {g : ℝ → ℂ} (hg : MemLp g 2) :
    MemLp (parityWave h q p g) 2 := by
  have h₁ := hg.comp_measurePreserving (Measure.measurePreserving_sub_left volume (2*q))
  have hc : Continuous (fun x => conj (oscillation h p (2*(x-q)))) := by
    unfold oscillation
    fun_prop
  exact h₁.mono (hc.aestronglyMeasurable.mul h₁.aestronglyMeasurable)
    (Eventually.of_forall fun x => (parityWave_norm h q p g x).le)

def parityLp (h q p : ℝ) (g : WaveSpace) : WaveSpace :=
  (parityWave_memLp h q p (Lp.memLp g)).toLp _

private theorem parityLp_ae (h q p : ℝ) (g : WaveSpace) :
    ⇑(parityLp h q p g) =ᵐ[volume] parityWave h q p g :=
  (parityWave_memLp h q p (Lp.memLp g)).coeFn_toLp

private theorem reflect_ae (q : ℝ) {f g : ℝ → ℂ} (he : f =ᵐ[volume] g) :
    ∀ᵐ x : ℝ, f (2*q-x) = g (2*q-x) :=
  (Measure.measurePreserving_sub_left volume (2*q)).quasiMeasurePreserving.ae_eq_comp he

def parityIsometry (h q p : ℝ) : WaveSpace →ₗᵢ[ℂ] WaveSpace where
  toFun := parityLp h q p
  map_add' f g := by
    apply Lp.ext
    filter_upwards [parityLp_ae h q p (f+g), parityLp_ae h q p f, parityLp_ae h q p g,
      Lp.coeFn_add (parityLp h q p f) (parityLp h q p g), reflect_ae q (Lp.coeFn_add f g)]
      with x hx h₁ h₂ h₃ h₄
    rw [hx, h₃, Pi.add_apply, h₁, h₂]
    simp only [parityWave, h₄, Pi.add_apply, mul_add]
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [parityLp_ae h q p (c • g), parityLp_ae h q p g,
      Lp.coeFn_smul c (parityLp h q p g), reflect_ae q (Lp.coeFn_smul c g)]
      with x hx h₁ h₂ h₃
    rw [hx, RingHom.id_apply, h₂, Pi.smul_apply, h₁]
    simp only [parityWave, h₃, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  norm_map' g := by
    let T := Measure.measurePreserving_sub_left (volume : Measure ℝ) (2*q)
    have H : ∀ᵐ x : ℝ, ‖parityLp h q p g x‖ = ‖Lp.compMeasurePreserving _ T g x‖ := by
      filter_upwards [parityLp_ae h q p g, Lp.coeFn_compMeasurePreserving g T] with x hx hy
      rw [hx, hy, parityWave_norm]
      rfl
    exact (le_antisymm (Lp.norm_le_norm_of_ae_le (H.mono fun _ hx => hx.le))
      (Lp.norm_le_norm_of_ae_le (H.mono fun _ hx => hx.ge))).trans (Lp.norm_compMeasurePreserving g T)

theorem parity_ae (h q p : ℝ) (g : WaveSpace) :
    ⇑(parityIsometry h q p g) =ᵐ[volume] parityWave h q p g := parityLp_ae h q p g

theorem parity_involutive (h q p : ℝ) : Function.Involutive (parityIsometry h q p) := by
  intro g
  apply Lp.ext
  filter_upwards [parity_ae h q p (parityIsometry h q p g),
    reflect_ae q (parity_ae h q p g)] with x hx hy
  rw [hx, parityWave, hy, parityWave, sub_sub_cancel, show 2*(2*q-x-q) = -(2*(x-q)) by ring]
  have he : oscillation h p (-(2*(x-q))) = conj (oscillation h p (2*(x-q))) := by
    simp [oscillation, ← Complex.exp_conj, map_ofNat]
    ring_nf
  rw [he, starRingEnd_self_apply, ← mul_assoc, Complex.conj_mul', oscillation_norm]
  simp

private theorem integrand_parity (h q p : ℝ) (f g : ℝ → ℂ) (y : ℝ) :
    oscillation h p y * f (q+y/2) * conj (g (q-y/2)) =
      f (q+y/2) * conj (parityWave h q p g (q+y/2)) := by
  rw [parityWave, show 2*(q+y/2-q) = y by ring, show 2*q-(q+y/2) = q-y/2 by ring,
    map_mul, starRingEnd_self_apply]
  ring

private theorem mul_conjugate_integrable {f g : ℝ → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    Integrable (fun x => f x * conj (g x)) := by
  have hw := hf.integrable_mul hg.star
  simpa only [Pi.mul_def, Pi.star_def, Complex.star_def] using hw

private theorem affine_integrable {F : ℝ → ℂ} (hF : Integrable F) (q : ℝ) :
    Integrable (fun y : ℝ => F (q+y/2)) := by
  have ht := (measurePreserving_add_left volume q).integrable_comp_of_integrable hF
  exact (integrable_comp_div_iff (F ∘ (fun x => q+x))
    (show (2:ℝ) ≠ 0 by norm_num)).mpr ht

theorem wigner_integrable_L2 (h q p : ℝ) {f g : ℝ → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    Integrable (fun y : ℝ => oscillation h p y * f (q+y/2) * conj (g (q-y/2))) := by
  have hi := mul_conjugate_integrable hf (parityWave_memLp h q p hg)
  simp_rw [integrand_parity]
  exact affine_integrable hi q

theorem wigner_parity (h q p : ℝ) (f g : ℝ → ℂ) :
    wigner h f g q p = ((π:ℂ)*h)⁻¹ * ∫ x, f x * conj (parityWave h q p g x) := by
  unfold wigner
  simp_rw [integrand_parity]
  rw [Measure.integral_comp_div (fun x => f (q+x) * conj (parityWave h q p g (q+x))) 2,
    integral_add_left_eq_self (fun x => f x * conj (parityWave h q p g x)) q,
    abs_of_pos (by norm_num : (0:ℝ)<2), Complex.real_smul]
  push_cast
  simp only [mul_inv_rev]
  ring

theorem wigner_ae (h q p : ℝ) {f f' g g' : ℝ → ℂ}
    (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g') :
    wigner h f g q p = wigner h f' g' q p := by
  rw [wigner_parity, wigner_parity]
  congr 1
  apply integral_congr_ae
  filter_upwards [hf, reflect_ae q hg] with x hx hy
  rw [hx, parityWave, hy, parityWave]

def wignerLp (h : ℝ) (f g : WaveSpace) (z : ℂ) := wigner h f g z.re z.im

theorem wignerLp_inner (h : ℝ) (f g : WaveSpace) (z : ℂ) :
    wignerLp h f g z = ((π:ℂ)*h)⁻¹ * inner ℂ (parityIsometry h z.re z.im g) f := by
  rw [wignerLp, wigner_parity, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [parity_ae h z.re z.im g] with x hx
  rw [RCLike.inner_apply, hx]

theorem wignerLp_bound {h : ℝ} (hh : 0 < h) (f g : WaveSpace) (z : ℂ) :
    ‖wignerLp h f g z‖ ≤ (π*h)⁻¹ * ‖f‖ * ‖g‖ := by
  rw [wignerLp_inner, norm_mul, norm_inv, ← Complex.ofReal_mul, Complex.norm_of_nonneg
    (by positivity)]
  apply (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)).trans
  rw [LinearIsometry.norm_map]
  exact le_of_eq (by ring)

#print axioms parity_involutive
#print axioms wigner_integrable_L2
#print axioms wigner_ae
#print axioms wignerLp_inner
#print axioms wignerLp_bound
end Wigner.Fock
