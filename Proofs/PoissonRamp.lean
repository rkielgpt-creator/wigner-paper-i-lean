module
public import RadonFilter
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-! The exact kernel of the Abel regularization of the Radon ramp. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Set Topology FourierTransform

private theorem first_laplace {a : ℂ} (ha : a.re < 0) :
    IntegrableOn (fun r : ℝ => (r:ℂ) * Complex.exp (a*r)) (Ioi 0) ∧
    (∫ r : ℝ in Ioi 0, (r:ℂ) * Complex.exp (a*r)) = 1/a^2 := by
  let F := fun r : ℝ => (r:ℂ) * Complex.exp (a*r)
  let G := fun r : ℝ => Complex.exp (a*r)
  have hi : IntegrableOn F (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=1) (p:=1)
      (by norm_num) (by norm_num) (neg_pos.mpr ha)
    simp only [Real.rpow_one, neg_neg] at h
    refine Integrable.mono' h (show Continuous F by unfold F; fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    simp [F, Complex.norm_exp, abs_of_pos (show 0 < r from hr)]
  refine ⟨hi, ?_⟩
  have hj : IntegrableOn G (Ioi 0) := integrableOn_exp_mul_complex_Ioi ha _
  have hd (r : ℝ) (_ : r ∈ Ioi 0) : HasDerivAt F (G r + a * F r) r := by
    have hc := (hasDerivAt_id' r).ofReal_comp
    convert hc.mul (hc.const_mul a).cexp using 1
    simp [F, G]
    ring
  have hk := Integrable.const_mul hi a
  have hm := Integrable.add hj hk
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hd hm hi
  have he := integral_Ioi_of_hasDerivAt_of_tendsto
    (show Continuous F by unfold F; fun_prop).continuousWithinAt hd hm ht
  rw [integral_add hj hk, integral_const_mul, show F 0 = 0 by simp [F]] at he
  unfold G at he
  rw [integral_exp_mul_complex_Ioi ha, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at he
  have hn : a ≠ 0 := fun h => by simp [h] at ha
  change (∫ r in Ioi 0, F r) = _
  field_simp at he ⊢
  linear_combination he

def poissonRamp (s r : ℝ) : ℂ :=
  (2 * (π:ℂ)) * ((|r|:ℝ) * Complex.exp ((-2 * (π:ℂ) * s) * (|r|:ℝ)))

private def dampedPhase (s x r : ℝ) :=
  Complex.exp (((2 * π * (r*x) : ℝ):ℂ) * Complex.I) * poissonRamp s r

private theorem half_ramp {s : ℝ} (hs : 0 < s) (x : ℝ) :
    IntegrableOn (dampedPhase s x) (Ioi 0) ∧
    (∫ r in Ioi 0, dampedPhase s x r) =
      (2*(π:ℂ)) * (1/(-2*(π:ℂ)*(s-Complex.I*x))^2) := by
  let a := -2*(π:ℂ)*(s-Complex.I*x)
  have hn : a.re < 0 := by
    simp [a]
    nlinarith [mul_pos pi_pos hs]
  obtain ⟨hi, he⟩ := first_laplace hn
  have h : EqOn (fun r : ℝ => (2*(π:ℂ)) * ((r:ℂ) * Complex.exp (a*r)))
      (dampedPhase s x) (Ioi 0) := by
    intro r hr
    unfold dampedPhase poissonRamp
    rw [abs_of_pos (show 0 < r from hr)]
    push_cast
    rw [show a*r = ↑(2:ℝ)*(π:ℂ)*((r:ℂ)*x)*Complex.I + -2*(π:ℂ)*s*r by
      unfold a; push_cast; ring, Complex.exp_add]
    push_cast
    ring
  refine ⟨IntegrableOn.congr_fun (Integrable.const_mul hi _) h measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi h, integral_const_mul, he]
private theorem ramp_split {g : ℝ → ℂ} (hp : IntegrableOn g (Ioi 0))
    (hn : IntegrableOn (fun r => g (-r)) (Ioi 0)) :
    Integrable g ∧
    (∫ r, g r) = (∫ r in Ioi 0, g r) + ∫ r in Ioi (0:ℝ), g (-r) := by
  have hn' : IntegrableOn g (Iic 0) := by
    have m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), m.integrableOn_map_iff]
    simp only [neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hn
  have hi := integrableOn_union.mpr ⟨hn', hp⟩
  rw [Iic_union_Ioi, integrableOn_univ] at hi
  refine ⟨hi, ?_⟩
  rw [integral_comp_neg_Ioi _ g, neg_zero, ← compl_Ioi, integral_add_compl measurableSet_Ioi hi]

theorem poissonRamp_inverse {s : ℝ} (hs : 0 < s) (x : ℝ) :
    𝓕⁻ (poissonRamp s) x = (((s^2-x^2)/(π*(s^2+x^2)^2):ℝ):ℂ) := by
  obtain ⟨hp,he⟩ := half_ramp hs x
  obtain ⟨hn,hf⟩ := half_ramp hs (-x)
  have neg : (fun r => dampedPhase s x (-r)) = dampedPhase s (-x) := by
    funext r
    simp [dampedPhase, poissonRamp]
  have h := (ramp_split hp (by rw [neg]; exact hn)).2
  rw [neg, he, hf] at h
  rw [Real.fourierInv_eq']
  simp only [Real.inner_apply, smul_eq_mul]
  refine h.trans ?_
  push_cast
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  have hp' : (s:ℂ)-Complex.I*x ≠ 0 := by
    intro hz
    have h0 := congrArg Complex.re hz
    simp at h0
    linarith
  have hn' : (s:ℂ)-Complex.I*(-x:ℂ) ≠ 0 := by
    intro hz
    have h0 := congrArg Complex.re hz
    simp at h0
    linarith
  have hd : (s:ℂ)^2 + (x:ℂ)^2 = ((s:ℂ)-Complex.I*x)*((s:ℂ)-Complex.I*(-x:ℂ)) := by
    ring_nf
    simp [Complex.I_sq]
  have heq : (s:ℂ)^2 - (x:ℂ)^2 = (((s:ℂ)-Complex.I*x)^2 + ((s:ℂ)-Complex.I*(-x:ℂ))^2)/2 := by
    ring_nf
    simp [Complex.I_sq, sub_eq_add_neg]
  rw [hd, heq]
  generalize (s:ℂ)-Complex.I*x = A at hp' ⊢
  generalize (s:ℂ)-Complex.I*(-x:ℂ) = B at hn' ⊢
  field_simp
  ring

theorem poissonRamp_integrable {s : ℝ} (hs : 0 < s) : Integrable (poissonRamp s) := by
  have hi := (half_ramp hs 0).1
  have e : dampedPhase s 0 = poissonRamp s := by funext r; simp [dampedPhase]
  rw [e] at hi
  have h : (fun r => poissonRamp s (-r)) = poissonRamp s := by funext r; simp [poissonRamp]
  exact (ramp_split hi (by rw [h]; exact hi)).1

#print axioms poissonRamp_inverse
#print axioms poissonRamp_integrable
end Wigner.Fock
