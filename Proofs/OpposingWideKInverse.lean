module
public import OpposingWideZInverse

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Wide
open Real Set
open scoped ContDiff

def kInverse (p : (ℝ × ℝ) × ℝ) : ℂ :=
  (p.1.1 * reciprocal (1/16) (p.2/2+p.1.2) : ℝ)

theorem k_inverse_smooth : ContDiff ℝ ∞ kInverse :=
  Complex.ofRealCLM.contDiff.comp (ContDiff.mul (by fun_prop)
    ((reciprocal_smooth _).comp (show ContDiff ℝ ∞
      (fun p : (ℝ × ℝ) × ℝ => p.2/2+p.1.2) by fun_prop)))

def kKey (b a z K : ℝ) (P Y : Fin 4 → ℝ) : ℝ × ℝ :=
  ((4*b*(a^2+z^2)/z)/(K^2*squareNorm P),2*scalarProd P Y/(K*squareNorm P))

theorem k_inverse_mul {b a z κ K k : ℝ} (hb : 1 ≤ b) (hz : 0 < z)
    (hκ : 0 < κ) (hK : κ ≤ K) {P Y : Fin 4 → ℝ}
    (hg : KGood κ K P Y) (hk : 3/8 ≤ |k|) :
    kInverse (kKey b a z K P Y,k) * (farDk b a z K P (farB K k P Y):ℂ) = 1 := by
  have hs : scalarProd P (farB K k P Y) = K*k/2*squareNorm P + 2*scalarProd P Y := by
    unfold scalarProd farB squareNorm
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hb' := zero_lt_one.trans_le hb
  have hK' := hκ.trans_le hK
  have hp := pos_of_mul_pos_right (lt_of_lt_of_le
    (by positivity : 0 < (κ/(1+κ))^2/64) hg.1) (sq_nonneg _)
  have hn := abs_pos.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/16) (k_separation hg hk))
  unfold kInverse kKey farDk
  dsimp only
  rw [reciprocal_eq (by norm_num) (k_separation hg hk),hs,← Complex.ofReal_mul,
    Complex.ofReal_eq_one]
  rw [mul_right_comm,← div_eq_mul_inv,div_eq_one_iff_eq hn]
  field_simp

theorem uniform_k_inverse {b κ : ℝ} (hb : 1 ≤ b) (hκ : 0 < κ) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {a z K : ℝ}, |a| ≤ 1/4 → z ∈ Icc (3/8:ℝ) 3 → κ ≤ K →
      ∀ P Y : Fin 4 → ℝ, KGood κ K P Y →
      UniformInverse N D {k | 3/8 ≤ |k| ∧ |k| ≤ 3}
        (fun k => farDk b a z K P (farB K k P Y)) := by
  let r := (κ/(1+κ))^2/64
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨D,hD,h⟩ := compact_slices k_inverse_smooth
    ((isCompact_Icc (a:=(0:ℝ)) (b:=128*b/r)).prod (isCompact_Icc (a:=-(1/8:ℝ)) (b:=1/8)))
    (isCompact_Icc (a:=(-3:ℝ)) (b:=3)) N
  refine ⟨D,hD,?_⟩
  intro a z K ha hz hK P Y hg
  have hb' := zero_lt_one.trans_le hb
  have hz' := lt_of_lt_of_le (by norm_num : (0:ℝ)<3/8) hz.1
  have hf := (far_coeff hb ha hz).2.2
  have hu : 4*b*(a^2+z^2)/z ≤ 128*b := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hf
    rw [div_le_iff₀ hz']
    linarith
  have hp : 0 < K^2*squareNorm P := hr.trans_le hg.1
  have hc : (4*b*(a^2+z^2)/z)/(K^2*squareNorm P) ∈ Icc 0 (128*b/r) :=
    ⟨by positivity,div_le_div₀ (by positivity) hu hr hg.1⟩
  have ht := h (kKey b a z K P Y) ⟨hc,abs_le.mp hg.2⟩
  refine ⟨fun k => kInverse (kKey b a z K P Y,k),
    k_inverse_smooth.comp (contDiff_const.prodMk contDiff_id),?_,?_⟩
  · exact fun _ hk => k_inverse_mul hb hz' hκ hK hg hk.1
  · exact fun _ hk => ht _ (abs_le.mp hk.2)

#print axioms k_inverse_smooth
#print axioms k_inverse_mul
#print axioms uniform_k_inverse
end Wigner.Opposing.Tube.Wide
