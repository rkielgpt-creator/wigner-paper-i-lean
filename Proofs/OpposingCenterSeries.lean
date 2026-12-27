module
public import OpposingWeightedCenter

@[expose] public section
noncomputable section
namespace Flandrin.OpposingCenter.Pure
open MeasureTheory Set Real InverseCutoff OpposingGlobal Wigner.Opposing.Tube

theorem strip_add {b σ L u v w : ℝ} {T : ℝ × ℝ → PhysOp 4} (hi : Integrable T)
    (hu : u ≤ v) (hw : v ≤ w) :
    (∫ p in strip b σ L u w, T p) =
    (∫ p in strip b σ L u v, T p) + (∫ p in strip b σ L v w, T p) := by
  let S := strip b σ L u v
  let D := strip b σ L v w
  have hx : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ v := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ x : ℝ ∂volume, x ≠ v by simp [ae_iff])
  have he : strip b σ L u w = S ∪ (D \ S) := by
    ext p
    simp only [S,D,strip,mem_ofPred_eq,mem_union,mem_sdiff,mem_Icc]
    grind
  have ha : D \ S =ᵐ[volume] D := by
    filter_upwards [hx] with p hp
    simp only [S,D,strip,mem_ofPred_eq,mem_sdiff,mem_Icc]
    grind
  have hd : Disjoint S (D \ S) := disjoint_left.mpr (fun _ h k => k.2 h)
  rw [he,setIntegral_union hd ((strip_measurable _ _ _ _ _).diff (strip_measurable _ _ _ _ _))
    hi.integrableOn hi.integrableOn,setIntegral_congr_set ha]

theorem strip_dyadic {b σ L A B : ℝ} {T : ℝ × ℝ → PhysOp 4} (hi : Integrable T)
    (hσ : σ ≤ 1) (hB : 0 ≤ B)
    (hl : ‖∫ p in strip b σ L σ 1, T p‖ ≤ A)
    (hh : ∀ q : ℝ, 1 ≤ q → ‖∫ p in strip b σ L q (2*q), T p‖ ≤ B * q⁻¹)
    (N : ℕ) : ‖∫ p in strip b σ L σ (2^N), T p‖ ≤ A+2*B := by
  suffices h : ‖∫ p in strip b σ L σ (2^N), T p‖ ≤ A+2*B*(1-(2^N:ℝ)⁻¹) by
    exact h.trans (add_le_add le_rfl
      (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))))
  induction N with
  | zero => simpa using hl
  | succ n ih =>
    have hq : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    have hq' : (2:ℝ)^n ≤ 2*2^n := by linarith
    rw [pow_succ',strip_add hi (hσ.trans hq) hq']
    refine (norm_add_le _ _).trans ((add_le_add ih (hh _ hq)).trans_eq ?_)
    rw [mul_inv_rev]
    ring

#print axioms strip_add
#print axioms strip_dyadic
end Flandrin.OpposingCenter.Pure
