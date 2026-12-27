module
public import ResponsePeak
public import LaplaceSpectrum

@[expose] public section
namespace Flandrin
open MeasureTheory Real Finset
noncomputable section
theorem response_meas (s b:ℝ) (K A:Fin 2→ℝ) : Measurable (fun v:ℝ=>squeezeResponse s b (-(2*Real.pi*v)) K A) := by
  unfold squeezeResponse sqCoefficient squeezeAmp positiveFreq;fun_prop
theorem response_bounds {s b:ℝ} (hs:0<s) (hb:0<b) (K A:Fin 2→ℝ) (hK:∀i,0<K i) (hA:∀i,0<A i) :
  ∃ B:ℝ, ∀v:ℝ, 0≤squeezeResponse s b v K A ∧ squeezeResponse s b v K A≤B := by
  let B (i j:Fin 2):=squeezeAmp (K i) (K j) (A i) (A j)*positiveFreq
    (s+2*A i*A j/(A i+A j)) (s*b+2/(A i+A j)) 0
  use ∑i,∑j,B i j
  intro v
  constructor
  · exact Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>(sqCoefficient_pos _ _ _ _ _ _ _ hs hb (hK i) (hK j) (hA i) (hA j)).le
  · apply Finset.sum_le_sum;intro i _;apply Finset.sum_le_sum;intro j _
    have ha:=hA i;have hc:=hA j;have hk:=hK i;have hl:=hK j
    unfold sqCoefficient B
    apply mul_le_mul_of_nonneg_left _ (by unfold squeezeAmp;positivity)
    unfold positiveFreq
    apply div_le_div_of_nonneg_left Real.pi_pos.le
    · positivity
    · apply Real.sqrt_le_sqrt;norm_num;positivity
theorem response_cauchy_integrable (d:ℕ) {s e b:ℝ} (hs:0<s) (he:0<e) (hb:0<b) (K A:Fin 2→ℝ) (hK:∀i,0<K i) (hA:∀i,0<A i) :
 Integrable (fun v:ℝ=>cauchyFreq (s*e) v*(squeezeResponse s b (-(2*Real.pi*v)) K A)^d) := by
  obtain ⟨B,hB⟩:=response_bounds hs hb K A hK hA
  have hh:=mul_pos hs he
  apply ((cauchyFreq_int hh).mul_const (B^d)).mono'
  · exact (((by unfold cauchyFreq;fun_prop : Measurable (cauchyFreq (s*e))).mul ((response_meas s b K A).pow_const d))).aestronglyMeasurable
  · filter_upwards with v
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (cauchyFreq_pos hh _).le (pow_nonneg (hB _).1 _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hB _).1 (hB _).2 _) (cauchyFreq_pos hh _).le
#print axioms response_cauchy_integrable
end
end Flandrin