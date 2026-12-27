module
public import WeylCoords

@[expose] public section

/-!
# Pairing the Weyl kernel with Schwartz waves

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's setup.tex 13-18 at 51e85f4e, using Account 5's Wigner integral.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Fock MeasureTheory Real
open scoped ComplexConjugate SchwartzMap

private theorem kernelTest_memLp (f g : 𝓢(ℝ, ℂ)) :
    MemLp (fun z : ℝ × ℝ => f z.2 * conj (g z.1)) 2 volume := by
  have hc : Continuous (fun z : ℝ × ℝ => f z.2 * conj (g z.1)) :=
    (f.continuous.comp continuous_snd).mul
      (Complex.continuous_conj.comp (g.continuous.comp continuous_fst))
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  have hi (u : 𝓢(ℝ, ℂ)) := (memLp_two_iff_integrable_sq_norm
    u.continuous.aestronglyMeasurable).mp (u.memLp 2 (by norm_num) volume)
  have hprod : Integrable (fun z : ℝ × ℝ => ‖g z.1‖ ^ 2 * ‖f z.2‖ ^ 2) volume :=
    (hi g).mul_prod (hi f)
  simpa only [norm_mul, RCLike.norm_conj, mul_pow, mul_comm] using hprod

private theorem symbolPair_integrable {h : ℝ} (hh : 0 < h) (a : 𝓢(ℂ, ℂ)) (f g : 𝓢(ℝ, ℂ)) :
    Integrable (fun z : ℂ => a z * wigner h f g z.re z.im) := by
  refine a.integrable.mul_bdd
    (c := (π*h)⁻¹ * ‖f.toLp 2 (volume : Measure ℝ)‖ * ‖g.toLp 2 (volume : Measure ℝ)‖)
    (wigner_plane_integrable hh f g).aestronglyMeasurable ?_
  filter_upwards with z
  rw [← wignerLp_schwartz]
  exact wignerLp_bound hh _ _ z

/-- For a fixed midpoint the phase has modulus one, so the symbol slice and the
wave correlation give an integrable product majorant for Fubini. -/
private theorem kernelSlice_pairing (h : ℝ) (a : 𝓢(ℂ, ℂ)) (f g : 𝓢(ℝ, ℂ)) (q : ℝ)
    (ha : Integrable (fun p : ℝ => a ⟨q, p⟩)) :
    (∫ t : ℝ, kernelSlice h a q t * (f (q + t/2) * conj (g (q - t/2)))) =
      ∫ p : ℝ, a ⟨q,p⟩ * wigner h f g q p := by
  let H := fun t p : ℝ => a ⟨q,p⟩ *
    (Fock.oscillation h p t * f (q+t/2) * conj (g (q-t/2)))
  have ht := wigner_integrable_L2 h q 0 (f.memLp 2 (by norm_num)) (g.memLp 2 (by norm_num))
  have hi : Integrable (Function.uncurry H) (volume.prod volume) := by
    have hc : Continuous (Function.uncurry H) := by
      unfold Function.uncurry H Fock.oscillation
      simp only [Complex.mk_eq_add_mul_I]
      fun_prop
    refine (ht.norm.mul_prod ha.norm).mono' hc.aestronglyMeasurable ?_
    filter_upwards with u
    simp only [Function.uncurry, H, norm_mul, oscillation_norm, one_mul, mul_comm, le_refl]
  calc
    _ = (2 * (π:ℂ) * h)⁻¹ * ∫ t : ℝ, ∫ p : ℝ, H t p := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      rw [kernelSlice, mul_assoc, ← integral_mul_const]
      simp only [H, mul_assoc]
    _ = _ := by
      rw [integral_integral_swap hi, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with p
      dsimp only [H]
      rw [integral_const_mul, wigner, mul_left_comm]

/-- The Weyl kernel paired against two waves equals the integral of the
symbol against the cross Wigner function, linear in the first wave. -/
theorem weylKernel_pairing {h : ℝ} (hh : 0 < h) (a : 𝓢(ℂ, ℂ)) (f g : 𝓢(ℝ, ℂ))
    (hm : MemLp (weylKernel h a) 2 volume) :
    kernelEntry (weylKernel h a) f g = ∫ z : ℂ, a z * wigner h f g z.re z.im := by
  have mp := MeasurePreserving.symm _ Complex.volume_preserving_equiv_real_prod
  have emb := Complex.measurableEquivRealProd.symm.measurableEmbedding
  have ha := (mp.integrable_comp_emb emb).mpr a.integrable
  have hj := (mp.integrable_comp_emb emb).mpr (symbolPair_integrable hh a f g)
  have hi : Integrable (fun z : ℝ × ℝ => weylKernel h a z * (f z.2 * conj (g z.1))) :=
    hm.integrable_mul (kernelTest_memLp f g)
  have hk := (kernelCoords_preserving.integrable_comp_emb kernelCoords_embedding).mpr hi
  rw [kernelEntry, ← kernelCoords_preserving.integral_comp kernelCoords_embedding,
    ← mp.integral_comp']
  refine (integral_prod _ hk).trans (Eq.trans ?_ (integral_prod _ hj).symm)
  apply integral_congr_ae
  filter_upwards [ha.prod_right_ae] with q hq
  simp only [Function.comp_apply, weylKernel_coords]
  exact kernelSlice_pairing h a f g q hq

#print axioms weylKernel_pairing
end Wigner.Walk
