module
public import OpposingWideSmooth

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Wide
open Real Set
open scoped ContDiff

abbrev Key := ℝ × ℝ × ℝ × ℝ

def zSlope (b : ℝ) (p : Key × ℝ) : ℝ :=
  p.1.2.1 - p.1.2.2.1/4 - ((p.2^2 - p.1.1^2)/(4*b) *
    (reciprocal (1/8) (p.1.1^2 + p.2^2))^2)*p.1.2.2.2

def zInverse (b : ℝ) (p : Key × ℝ) : ℂ :=
  (p.1.2.1 * reciprocal (1/(32768*b)) (zSlope b p) : ℝ)

theorem z_inverse_smooth (b : ℝ) : ContDiff ℝ ∞ (zInverse b) := by
  have hF := (reciprocal_smooth (1/8)).comp
    (show ContDiff ℝ ∞ (fun p : Key × ℝ => p.1.1^2+p.2^2) by fun_prop)
  have hs : ContDiff ℝ ∞ (zSlope b) := by
    unfold zSlope
    exact ContDiff.sub (by fun_prop) (ContDiff.mul
       (ContDiff.mul (by fun_prop) (hF.pow 2)) (by fun_prop))
  exact Complex.ofRealCLM.contDiff.comp
    (ContDiff.mul (by fun_prop) ((reciprocal_smooth _).comp hs))

def zKey (a : ℝ) (P B : Fin 4 → ℝ) : Key :=
  let d := 1+squareNorm P+squareNorm B
  (a,d⁻¹,squareNorm P/d,squareNorm B/d)

theorem z_inverse_mul {b a z : ℝ} (hb : 1 ≤ b) (ha : |a| ≤ 1/4)
    (hz : z ∈ Icc (3/8:ℝ) 3) {P B : Fin 4 → ℝ}
    (hg : ZGood b (squareNorm P) (squareNorm B)) :
    zInverse b (zKey a P B,z) * (farDz b a z P B:ℂ) = 1 := by
  have hb' := zero_lt_one.trans_le hb
  have hp := squareNorm_nonneg P
  have hv := squareNorm_nonneg B
  let d := 1+squareNorm P+squareNorm B
  have hd : 0 < d := by unfold d; positivity
  have hf : 1/8 ≤ |a^2+z^2| :=
    (show 1/8 ≤ a^2+z^2 by nlinarith only [hz.1,sq_nonneg a,sq_nonneg (z-3/8)]).trans
      (le_abs_self _)
  have hs : zSlope b (zKey a P B,z) = farDz b a z P B/d := by
    unfold zSlope zKey farDz d
    dsimp only
    rw [reciprocal_eq (by norm_num) hf]
    simp only [div_eq_mul_inv,mul_inv,inv_pow]
    ring
  have hs' : 1/(32768*b) ≤ |farDz b a z P B/d| := by
    rw [abs_div,abs_of_pos hd,le_div_iff₀ hd,one_div,inv_mul_eq_div]
    exact z_separation hb ha hz hg
  have hne := abs_pos.mp (lt_of_lt_of_le (by positivity : 0 < 1/(32768*b)) hs')
  have hd' : farDz b a z P B ≠ 0 := (div_ne_zero_iff.mp hne).1
  unfold zInverse
  rw [hs,reciprocal_eq (by positivity) hs',← Complex.ofReal_mul,Complex.ofReal_eq_one]
  change d⁻¹ * (farDz b a z P B / d)⁻¹ * farDz b a z P B = 1
  field_simp

def UniformInverse (N : ℕ) (D : ℝ) (S : Set ℝ) (d : ℝ → ℝ) : Prop :=
  ∃ r : ℝ → ℂ, ContDiff ℝ ∞ r ∧ (∀ t ∈ S, r t * (d t:ℂ) = 1) ∧
    ∀ t ∈ S, ∀ j ≤ N, ‖iteratedDeriv j r t‖ ≤ D

theorem uniform_z_inverse {b : ℝ} (hb : 1 ≤ b) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {a : ℝ}, |a| ≤ 1/4 → ∀ P B : Fin 4 → ℝ,
      ZGood b (squareNorm P) (squareNorm B) →
      UniformInverse N D (Icc (3/8) 3) (fun z => farDz b a z P B) := by
  let U := Icc (0:ℝ) 1
  have hc : IsCompact U := isCompact_Icc
  obtain ⟨D,hD,h⟩ := compact_slices (z_inverse_smooth b)
    ((isCompact_Icc (a:=-(1/4:ℝ)) (b:=1/4)).prod (hc.prod (hc.prod hc)))
    (isCompact_Icc (a:=(3/8:ℝ)) (b:=3)) N
  refine ⟨D,hD,?_⟩
  intro a ha P B hg
  have hp := squareNorm_nonneg P
  have hv := squareNorm_nonneg B
  let d := 1+squareNorm P+squareNorm B
  have hd : 0 < d := by unfold d; positivity
  have hu : d⁻¹ ∈ U :=
    ⟨(inv_pos.mpr hd).le,inv_le_one_of_one_le₀ (by unfold d; linarith)⟩
  have hu₁ : squareNorm P / d ∈ U :=
    ⟨by positivity,(div_le_one hd).mpr (by unfold d; linarith)⟩
  have hu₂ : squareNorm B / d ∈ U :=
    ⟨by positivity,(div_le_one hd).mpr (by unfold d; linarith)⟩
  refine ⟨fun z => zInverse b (zKey a P B,z),
    (z_inverse_smooth b).comp (contDiff_const.prodMk contDiff_id),?_,?_⟩
  · exact fun _ hz => z_inverse_mul hb ha hz hg
  · exact h (zKey a P B) ⟨abs_le.mp ha,hu,hu₁,hu₂⟩

#print axioms z_inverse_smooth
#print axioms z_inverse_mul
#print axioms uniform_z_inverse
end Wigner.Opposing.Tube.Wide
