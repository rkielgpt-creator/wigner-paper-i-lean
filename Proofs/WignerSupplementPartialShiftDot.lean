module
public import WignerSupplementOscillatorGraphDot
public import Mathlib.Topology.Algebra.InfiniteSum.Order

@[expose] public section

/-! Bounded weighted partial pullbacks in the actual oscillator graph
coordinates.  A partially defined output-to-source shift has injective
source index on its valid domain; each coefficient is bounded.  This
gives a genuine ℓ² operator bound, not just a pointwise bound on basis
vectors, including arbitrary superpositions. -/

open scoped ENNReal BigOperators

namespace Wigner.SupplementPV

noncomputable section
variable {ι : Type*}

def partialShiftCoeffDot (S : Set ι) (σ : S→ι) (a : S→ℂ)
    (z : OscillatorCoeffSpaceDot ι) (k : ι) : ℂ := by
  classical
  exact if hk : k ∈ S then a ⟨k,hk⟩*z (σ ⟨k,hk⟩) else 0

private theorem finite_partial_shift_sq_dot (S : Set ι) (σ : S→ι)
    (hσ : Function.Injective σ) (a : S→ℂ) (C : ℝ) (_hC : 0 ≤ C)
    (ha : ∀ k, ‖a k‖ ≤ C) (z : OscillatorCoeffSpaceDot ι)
    (t : Finset ι) :
    (∑ k ∈ t, ‖partialShiftCoeffDot S σ a z k‖^2) ≤ C^2*‖z‖^2 := by
  classical
  let g : ι→ι := fun k => if hk:k∈S then σ ⟨k,hk⟩ else k
  have hinj : Set.InjOn g (↑(t.filter fun k => k∈S) : Set ι) := by
    intro i hi j hj heq
    have hiS := (Finset.mem_filter.mp hi).2
    have hjS := (Finset.mem_filter.mp hj).2
    have he : σ ⟨i,hiS⟩ = σ ⟨j,hjS⟩ := by simpa [g,hiS,hjS] using heq
    exact congrArg Subtype.val (hσ he)
  have hsum : Summable (fun k : ι => ‖z k‖^2) := by
    have h := (lp.hasSum_norm (show 0 < (2:ℝ≥0∞).toReal by norm_num) z).summable
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using h
  have he : (∑' k : ι, ‖z k‖^2) = ‖z‖^2 := by
    symm
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      lp.norm_rpow_eq_tsum (show 0 < (2:ℝ≥0∞).toReal by norm_num) z
  calc
    _ = ∑ k ∈ t.filter (fun k => k∈S), ‖partialShiftCoeffDot S σ a z k‖^2 := by
      symm
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases h : k∈S <;> simp [partialShiftCoeffDot,h]
    _ ≤ ∑ k ∈ t.filter (fun k => k∈S), C^2*‖z (g k)‖^2 := by
      apply Finset.sum_le_sum
      intro k hk
      have h := (Finset.mem_filter.mp hk).2
      simp only [partialShiftCoeffDot,g,dite_eq_left h,norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha ⟨k,h⟩) _) (sq_nonneg _)
    _ = C^2 * (∑ k ∈ (t.filter (fun k => k∈S)).image g, ‖z k‖^2) := by
      rw [Finset.mul_sum,Finset.sum_image hinj]
    _ ≤ C^2*(∑' k, ‖z k‖^2) := mul_le_mul_of_nonneg_left
      (hsum.sum_le_tsum _ (fun k _ => sq_nonneg _)) (sq_nonneg C)
    _ = _ := by rw [he]

theorem partialShift_mem_dot (S : Set ι) (σ : S→ι) (hσ : Function.Injective σ)
    (a : S→ℂ) (C : ℝ) (hC : 0 ≤ C) (ha : ∀ k, ‖a k‖ ≤ C)
    (z : OscillatorCoeffSpaceDot ι) :
    Memℓp (partialShiftCoeffDot S σ a z) 2 := by
  apply (memℓp_gen_iff'' (show 0 < (2:ℝ≥0∞).toReal by norm_num)).mpr
  refine ⟨C^2*‖z‖^2,by positivity,?_⟩
  intro t
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    finite_partial_shift_sq_dot S σ hσ a C hC ha z t

def partialShiftLinearDot (S : Set ι) (σ : S→ι) (hσ : Function.Injective σ)
    (a : S→ℂ) (C : ℝ) (hC : 0 ≤ C) (ha : ∀ k, ‖a k‖ ≤ C) :
    OscillatorCoeffSpaceDot ι →ₗ[ℂ] OscillatorCoeffSpaceDot ι where
  toFun z := ⟨partialShiftCoeffDot S σ a z,partialShift_mem_dot S σ hσ a C hC ha z⟩
  map_add' x y := by
    ext k
    change partialShiftCoeffDot S σ a (x+y) k =
      partialShiftCoeffDot S σ a x k + partialShiftCoeffDot S σ a y k
    by_cases hk:k∈S <;> simp [partialShiftCoeffDot,hk,mul_add]
  map_smul' c x := by
    ext k
    change partialShiftCoeffDot S σ a (c • x) k = c*partialShiftCoeffDot S σ a x k
    by_cases hk:k∈S
    · simp [partialShiftCoeffDot,hk,mul_left_comm,smul_eq_mul]
    · simp [partialShiftCoeffDot,hk]

theorem partialShift_norm_dot (S : Set ι) (σ : S→ι) (hσ : Function.Injective σ)
    (a : S→ℂ) (C : ℝ) (hC : 0 ≤ C) (ha : ∀ k, ‖a k‖ ≤ C)
    (z : OscillatorCoeffSpaceDot ι) :
    ‖partialShiftLinearDot S σ hσ a C hC ha z‖ ≤ C*‖z‖ := by
  let y := partialShiftLinearDot S σ hσ a C hC ha z
  have hs : HasSum (fun k : ι => ‖y k‖^2) (‖y‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      lp.hasSum_norm (show 0 < (2:ℝ≥0∞).toReal by norm_num) y
  have hbound : ‖y‖^2 ≤ C^2*‖z‖^2 := le_of_tendsto hs
    (Filter.Eventually.of_forall fun t => finite_partial_shift_sq_dot S σ hσ a C hC ha z t)
  have hn : 0 ≤ C*‖z‖ := mul_nonneg hC (norm_nonneg _)
  change ‖y‖ ≤ C*‖z‖
  nlinarith [norm_nonneg y,hn,hbound]

def partialShiftOpDot (S : Set ι) (σ : S→ι) (hσ : Function.Injective σ)
    (a : S→ℂ) (C : ℝ) (hC : 0 ≤ C) (ha : ∀ k, ‖a k‖ ≤ C) :
    OscillatorCoeffSpaceDot ι →L[ℂ] OscillatorCoeffSpaceDot ι :=
  (partialShiftLinearDot S σ hσ a C hC ha).mkContinuous C
    (partialShift_norm_dot S σ hσ a C hC ha)

theorem partialShiftOp_apply_dot (S : Set ι) (σ : S→ι) (hσ : Function.Injective σ)
    (a : S→ℂ) (C : ℝ) (hC : 0 ≤ C) (ha : ∀ k, ‖a k‖ ≤ C)
    (z : OscillatorCoeffSpaceDot ι) (k : ι) :
    partialShiftOpDot S σ hσ a C hC ha z k = partialShiftCoeffDot S σ a z k := rfl

theorem partialShiftOp_norm_dot (S : Set ι) (σ : S→ι) (hσ : Function.Injective σ)
    (a : S→ℂ) (C : ℝ) (hC : 0 ≤ C) (ha : ∀ k, ‖a k‖ ≤ C) :
    ‖partialShiftOpDot S σ hσ a C hC ha‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (partialShift_norm_dot S σ hσ a C hC ha)

#print axioms partialShift_mem_dot
#print axioms partialShift_norm_dot
#print axioms partialShiftOp_apply_dot
#print axioms partialShiftOp_norm_dot

end
end Wigner.SupplementPV

