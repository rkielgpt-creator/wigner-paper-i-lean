module
public import WalkTransport

@[expose] public section

/-!
# Physical implementation of the momentum shear

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's setup.tex 30-42 at 32b38a93. At unit Planck scale, multiplication
by exp(icx²/2) intertwines displaced parities at (q,p) and (q,p+cq).
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Fock MeasureTheory Filter
open scoped ComplexConjugate

def chirpPhase (c x : ℝ) : ℂ := Complex.exp (((c * x^2 / 2 : ℝ) : ℂ) * Complex.I)

private theorem chirpPhase_norm (c x : ℝ) : ‖chirpPhase c x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem chirp_memLp (c : ℝ) (f : WaveSpace) :
    MemLp (fun x => chirpPhase c x * f x) 2 := by
  have hc : Continuous (chirpPhase c) := by
    unfold chirpPhase
    fun_prop
  apply (Lp.memLp f).mono (hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  filter_upwards with x
  rw [Pi.mul_apply, norm_mul, chirpPhase_norm, one_mul]

def chirpLp (c : ℝ) (f : WaveSpace) : WaveSpace := (chirp_memLp c f).toLp _

private theorem chirpLp_ae (c : ℝ) (f : WaveSpace) :
    ⇑(chirpLp c f) =ᵐ[volume] fun x => chirpPhase c x * f x :=
  (chirp_memLp c f).coeFn_toLp

theorem chirpLp_inv (c : ℝ) (f : WaveSpace) : chirpLp (-c) (chirpLp c f) = f := by
  apply Lp.ext
  filter_upwards [chirpLp_ae (-c) (chirpLp c f), chirpLp_ae c f] with x hx hy
  rw [hx, hy, ← mul_assoc, chirpPhase, chirpPhase, ← Complex.exp_add]
  simp [neg_mul, neg_div]

/-- Unitary multiplication by the quadratic phase on physical L². -/
def waveChirp (c : ℝ) : WaveSpace ≃ₗᵢ[ℂ] WaveSpace where
  toFun := chirpLp c
  invFun := chirpLp (-c)
  left_inv := chirpLp_inv c
  right_inv f := by simpa only [neg_neg] using chirpLp_inv (-c) f
  map_add' f g := by
    apply Lp.ext
    filter_upwards [chirpLp_ae c (f+g), chirpLp_ae c f, chirpLp_ae c g, Lp.coeFn_add f g,
      Lp.coeFn_add (chirpLp c f) (chirpLp c g)] with x hx hf hg hs ht
    rw [hx, ht, Pi.add_apply, hf, hg, hs, Pi.add_apply, mul_add]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [chirpLp_ae c (a • f), chirpLp_ae c f, Lp.coeFn_smul a f,
      Lp.coeFn_smul a (chirpLp c f)] with x hx hf hs ht
    rw [hx, RingHom.id_apply, ht, Pi.smul_apply, hf, hs, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, mul_left_comm]
  norm_map' f := by
    change ‖chirpLp c f‖ = ‖f‖
    apply Lp.norm_eq_norm_of_ae_eq
    filter_upwards [chirpLp_ae c f] with x hx
    rw [hx, norm_mul, chirpPhase_norm, one_mul]

theorem waveChirp_ae (c : ℝ) (f : WaveSpace) :
    ⇑(waveChirp c f) =ᵐ[volume] fun x => chirpPhase c x * f x := chirpLp_ae c f

private theorem chirpPhase_reflect (c q p x : ℝ) :
    conj (oscillation 1 (p+c*q) (2*(x-q))) * chirpPhase c (2*q-x) =
      chirpPhase c x * conj (oscillation 1 p (2*(x-q))) := by
  simp only [chirpPhase, Wigner.Fock.oscillation, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem parity_waveChirp (c q p : ℝ) (f : WaveSpace) :
    parityIsometry 1 q (p+c*q) (waveChirp c f) = waveChirp c (parityIsometry 1 q p f) := by
  apply Lp.ext
  have he := (Measure.measurePreserving_sub_left volume (2*q)).quasiMeasurePreserving
    |>.ae_eq_comp (waveChirp_ae c f)
  filter_upwards [parity_ae 1 q (p+c*q) (waveChirp c f), he,
    waveChirp_ae c (parityIsometry 1 q p f), parity_ae 1 q p f] with x hx hy hz hw
  change waveChirp c f (2*q-x) = chirpPhase c (2*q-x) * f (2*q-x) at hy
  rw [hx, parityWave, hy, hz, hw, parityWave, ← mul_assoc, chirpPhase_reflect, mul_assoc]

theorem implements_chirp (c : ℝ) : Implements (phaseChirp c) := by
  refine ⟨waveChirp c, fun f g z => ?_⟩
  rw [wignerLp_inner, wignerLp_inner]
  simp only [phaseChirp, parity_waveChirp, LinearIsometryEquiv.inner_map_map]

#print axioms waveChirp
#print axioms parity_waveChirp
#print axioms implements_chirp
end Wigner.Walk
