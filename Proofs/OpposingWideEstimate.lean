module
public import OpposingWideIdentity

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Wide
open Real Set MeasureTheory Flandrin.OpposingCutoff.Small Flandrin.OpposingCutoff
open Flandrin.OpposingTemporal.Stationary.Low (shear_pos)
open scoped Real ContDiff

theorem normalized_bounds {e L l c δ : ℝ} {j : ℕ} {χ : ℝ → ℝ}
    (hc : 0 < c) (hδ : δ ≤ 1/(16*shearB e))
    (hχ : ContDiff ℝ ∞ χ) (hs : ∀ x, δ < |x| → χ x = 0) :
    NormalizedBounds e L l c j χ := by
  have hκ : 0 < c/8 := by positivity
  obtain ⟨B,hB,hj⟩ := packet_jets hχ e L l c j
  obtain ⟨A,hA,hd⟩ := box_decay (shear_pos e) hκ 3
  let D := B+A*B
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨D,21,hD,?_⟩
  intro R q K s X Y
  let F := pulled e L R l c q K j χ X Y
  have hx := weight_pos X
  have hy := weight_pos Y
  have hK := hκ.trans_le s.ratio
  have hR := zero_lt_one.trans_le s.scale
  have hq := s.time
  have hw := packet_window e L R l c q K j χ X Y
  refine ⟨s.pulled_window X Y,?_⟩
  change (∀ p, ‖F p‖ ≤ D*(2+K)^21/q^2*weight X*weight Y) ∧
    (‖Y‖ ≤ hole (c/8)/2 ∨ (2*edge (shearB e))*(1+K) ≤ ‖Y‖ →
      ∀ {l' u' : ℝ}, Band l' u' →
      ‖∫ p in Icc (3/8:ℝ) 3 ×ˢ Icc l' u', F p‖ ≤
        D*(2+K)^21/q^2/(R*q)^3 * weight X * weight Y)
  by_cases hu : K*q ≤ 1/4
  swap
  · have he : F = 0 := s.pulled_zero hδ hs hu X Y
    rw [he]
    constructor
    · intro p
      rw [Pi.zero_apply,norm_zero]
      positivity
    · intro _ l' u' _
      simp only [Pi.zero_apply,integral_zero,norm_zero]
      positivity
  have hjet := hj s hu X Y
  have hcost : 0 ≤ B*(2+K)^21*weight X*weight Y := by positivity
  have hnorm : ‖((q:ℂ)^2)⁻¹‖ = (q^2)⁻¹ := by
    rw [norm_inv,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq]
  unfold F
  constructor
  · intro p
    rw [s.pulled_eq hu,norm_mul,hnorm,norm_mul,cartWave,norm_wave,mul_one]
    refine (mul_le_mul_of_nonneg_left (hw.pointwise hjet hcost p) (by positivity : 0 ≤ (q^2)⁻¹)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show B ≤ D from le_add_of_nonneg_right (mul_nonneg hA hB))
          (by positivity : 0 ≤ (2+K)^21)) (sq_nonneg q)) hx.le) hy.le)
    ring
  · intro hY l' u' hband
    have hb := hd (q:=q) s.scale_inverse s.ratio (mul_pos hR hq).ne' hband hcost X Y
      (s.outside Y hY) _ (packet_smooth hχ _ _ _ _ _ _ _ _ _ _) hw hjet
    simp_rw [s.pulled_eq hu]
    rw [integral_const_mul,norm_mul,hnorm]
    rw [abs_of_pos (mul_pos hR hq)] at hb
    refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (q^2)⁻¹)).trans ?_
    calc
      _ = (A*B)*(2+K)^21/q^2/(R*q)^3 * weight X * weight Y := by ring
      _ ≤ _ := by
        have hle : A*B ≤ D := le_add_of_nonneg_left hB
        gcongr

#print axioms normalized_bounds
end Wigner.Opposing.Tube.Wide
