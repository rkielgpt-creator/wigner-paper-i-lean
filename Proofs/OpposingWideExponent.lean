module
public import OpposingWideCompact

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Wide
open Real Set
open scoped Real ContDiff

def loss (b : ℝ) := 1/(40*b)

theorem exponent_value {z : ℝ} (hz : z ∈ Icc (3/8:ℝ) 3) (b a K k : ℝ) (P Y : Fin 4 → ℝ) :
    exponent b a K P Y (z,k) =
      ((-squareNorm P/4 - squareNorm (farB K k P Y)/(4*b*(a^2+z^2))) : ℝ) := by
  have hf : 1/8 ≤ |a^2+z^2| :=
    (show 1/8 ≤ a^2+z^2 by nlinarith only [hz.1,sq_nonneg a,sq_nonneg (z-3/8)]).trans
      (le_abs_self _)
  unfold exponent
  dsimp only
  rw [reciprocal_eq (by norm_num) hf,← div_eq_mul_inv,div_div]

theorem exponent_gap {b a z : ℝ} (hb : 1 ≤ b) (ha : |a| ≤ 1/4)
    (hz : z ∈ Icc (3/8:ℝ) 3) (K k : ℝ) (P Y : Fin 4 → ℝ) :
    (exponent b a K P Y (z,k)).re ≤ -loss b * energy K k P Y := by
  have hb' := zero_lt_one.trans_le hb
  have hz' := lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/8) hz.1
  have ha' := pow_le_pow_left₀ (abs_nonneg a) ha 2
  rw [sq_abs] at ha'
  have hz'' := pow_le_pow_left₀ hz'.le hz.2 2
  have hf : a^2+z^2 ≤ 10 := by linarith only [hz'',ha']
  have hv := squareNorm_nonneg (farB K k P Y)
  have hp := squareNorm_nonneg P
  have h₁ : loss b ≤ 1/4 := by unfold loss; gcongr; linarith
  have h₂ : loss b ≤ 1/(4*b*(a^2+z^2)) := by
    unfold loss
    apply one_div_le_one_div_of_le (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hf hb'.le]
  rw [exponent_value hz,Complex.ofReal_re,energy]
  linarith only [mul_le_mul_of_nonneg_right h₁ hp,mul_le_mul_of_nonneg_right h₂ hv,
    show (1/(4*b*(a^2+z^2)))*squareNorm (farB K k P Y) =
      squareNorm (farB K k P Y)/(4*b*(a^2+z^2)) by ring]

theorem exponent_jets (b : ℝ) (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a K : ℝ}, |a| ≤ 1/4 → 0 < K → ∀ P Y : Fin 4 → ℝ,
      ∀ z ∈ Icc (3/8:ℝ) 3, ∀ k : ℝ, 3/8 ≤ |k| → |k| ≤ 3 → ∀ n ≤ N,
      let h := exponent b a K P Y
      let E := C*(2+K)^3 * (1+energy K k P Y)
      ‖iteratedDeriv n (fun t => h (t,k)) z‖ ≤ E ∧
      ‖iteratedDeriv n (fun t => h (z,t)) k‖ ≤ E := by
  have hc : IsCompact smallBox :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  obtain ⟨B,hB,h⟩ := compact_boxes (model_smooth b) hc N
  refine ⟨1+B,le_add_of_nonneg_right hB,?_⟩
  intro a K ha hK P Y z hz k hk₁ hk n hn
  let Q := energy K k P Y
  have hQ : 0 ≤ Q := energy_nonneg _ _ _ _
  let T := size K Q
  have hT : 0 < T := by unfold T size; positivity
  let p := modelData a K T P Y
  have h₀ := h p (model_mem ha hK hk P Y) z hz k hk₁ hk n hn
  have hs : T*B ≤ (1+B)*(2+K)^3*(1+Q) := by
    rw [show (1+B)*(2+K)^3*(1+Q) = T*(1+B) by unfold T size; ring]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hT.le
  dsimp only
  constructor
  · have hf : ContDiff ℝ ∞ (fun t => model b (p,t,k)) :=
      (model_smooth b).comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
    simp_rw [exponent_eq hT]
    rw [iteratedDeriv_const_mul (T:ℂ) (hf.of_le (by simp)).contDiffAt,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT]
    exact (mul_le_mul_of_nonneg_left h₀.1 hT.le).trans hs
  · have hf : ContDiff ℝ ∞ (fun t => model b (p,z,t)) :=
      (model_smooth b).comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
    simp_rw [exponent_eq hT]
    rw [iteratedDeriv_const_mul (T:ℂ) (hf.of_le (by simp)).contDiffAt,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT]
    exact (mul_le_mul_of_nonneg_left h₀.2 hT.le).trans hs

#print axioms exponent_value
#print axioms exponent_gap
#print axioms exponent_jets
end Wigner.Opposing.Tube.Wide
