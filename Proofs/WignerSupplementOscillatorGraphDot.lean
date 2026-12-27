module
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace

@[expose] public section

/-! The actual oscillator diagonal graph domain in Hermite coordinates,
Supplement (5.2). Use a separate graph coordinate u=Hf: D is ℓ²,
embedding J is division by the positive oscillator weight. The range is
exactly the square-summable weighted domain; it is not assumed to be
all of the physical Hilbert space. The graph norm is ‖Hf‖; for d≥1 it
is equivalent to the customary sum graph norm by ‖f‖≤‖Hf‖. -/

open scoped InnerProductSpace ENNReal BigOperators

namespace Wigner.SupplementPV

noncomputable section
variable {ι : Type*}

abbrev OscillatorCoeffSpaceDot (ι : Type*) := lp (fun _ : ι => ℂ) 2

def spectralGraphEmbeddingLinearDot (w : ι → ℝ) (hw : ∀ k, 1 ≤ w k) :
    OscillatorCoeffSpaceDot ι →ₗ[ℂ] OscillatorCoeffSpaceDot ι where
  toFun z := ⟨fun k => (w k:ℂ)⁻¹*z k, z.memℓp.mono' (fun k => by
    have hk : 0 < w k := (by norm_num : (0:ℝ)<1).trans_le (hw k)
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (hw k)))⟩
  map_add' x y := by
    ext k
    exact mul_add _ _ _
  map_smul' c z := by
    ext k
    exact mul_left_comm _ _ _

def spectralGraphEmbeddingDot (w : ι→ℝ) (hw : ∀ k, 1 ≤ w k) :
    OscillatorCoeffSpaceDot ι →L[ℂ] OscillatorCoeffSpaceDot ι :=
  (spectralGraphEmbeddingLinearDot w hw).mkContinuous 1 (fun z => by
    rw [one_mul]
    apply lp.norm_mono (by norm_num)
    intro k
    change ‖(w k:ℂ)⁻¹*z k‖ ≤ ‖z k‖
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [hw k])]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (hw k)))

theorem spectralGraphEmbedding_apply_dot (w : ι→ℝ) (hw : ∀ k, 1 ≤ w k)
    (z : OscillatorCoeffSpaceDot ι) (k : ι) :
    spectralGraphEmbeddingDot w hw z k = (w k:ℂ)⁻¹*z k := rfl

theorem spectralGraphEmbedding_injective_dot (w : ι→ℝ) (hw : ∀ k, 1 ≤ w k) :
    Function.Injective (spectralGraphEmbeddingDot w hw) := by
  intro x y h
  ext k
  have hz : (w k:ℂ) ≠ 0 := by exact_mod_cast (show w k ≠ 0 by linarith [hw k])
  have h' := congrArg (fun z : OscillatorCoeffSpaceDot ι => z k) h
  simp only [spectralGraphEmbedding_apply_dot] at h'
  exact mul_left_cancel₀ (inv_ne_zero hz) h'

/-- Actual domain characterization: represent exactly those physical
coefficient vectors whose oscillator-weighted sequence lies in ℓ². -/
theorem spectralGraphEmbedding_range_dot (w : ι→ℝ) (hw : ∀ k, 1 ≤ w k)
    (x : OscillatorCoeffSpaceDot ι) :
    x ∈ Set.range (spectralGraphEmbeddingDot w hw) ↔
      Memℓp (fun k => (w k:ℂ)*x k) 2 := by
  constructor
  · rintro ⟨z,rfl⟩
    have heq : (fun k => (w k:ℂ)*spectralGraphEmbeddingDot w hw z k) = fun k => z k := by
      funext k
      rw [spectralGraphEmbedding_apply_dot,← mul_assoc,mul_inv_cancel₀,one_mul]
      exact_mod_cast (show w k ≠ 0 by linarith [hw k])
    rw [heq]
    exact z.memℓp
  · intro hx
    refine ⟨⟨_,hx⟩,?_⟩
    ext k
    rw [spectralGraphEmbedding_apply_dot]
    change (w k:ℂ)⁻¹*((w k:ℂ)*x k)=x k
    rw [← mul_assoc,inv_mul_cancel₀,one_mul]
    exact_mod_cast (show w k ≠ 0 by linarith [hw k])

/-- J is symmetric as an operator on scalar Hilbert coefficients.  This
is the oscillator H symmetry when graph coordinates Hf are used. -/
theorem spectralGraphEmbedding_symmetric_dot (w : ι→ℝ) (hw : ∀ k, 1 ≤ w k)
    (x y : OscillatorCoeffSpaceDot ι) :
    ⟪spectralGraphEmbeddingDot w hw x,y⟫_ℂ =
      ⟪x,spectralGraphEmbeddingDot w hw y⟫_ℂ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  congr 1
  funext k
  rw [spectralGraphEmbedding_apply_dot,spectralGraphEmbedding_apply_dot]
  simp only [RCLike.inner_apply,map_mul,map_inv₀,Complex.conj_ofReal]
  ring

/-- Genuine E_N inverse-vector bound: only the support lower edge
w(k)≥N matters. The upper edge w(k)<2N is retained for literal band
selection but is not needed for this estimate. -/
theorem spectralGraphEmbedding_band_bound_dot (w : ι→ℝ) (hw : ∀ k, 1 ≤ w k)
    (N : ℝ) (hN : 0 < N) (v : OscillatorCoeffSpaceDot ι)
    (hband : ∀ k, v k ≠ 0 → N ≤ w k ∧ w k < 2*N) :
    ‖spectralGraphEmbeddingDot w hw v‖ ≤ ‖v‖/N := by
  have h : ∀ k, ‖spectralGraphEmbeddingDot w hw v k‖ ≤
      ‖((1/N:ℝ):ℂ) • v k‖ := by
    intro k
    by_cases hk : v k = 0
    · simp [spectralGraphEmbedding_apply_dot,hk]
    · have hpos : 0 < w k := (by norm_num : (0:ℝ)<1).trans_le (hw k)
      rw [spectralGraphEmbedding_apply_dot,norm_mul,norm_inv,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hpos,norm_smul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ (1/N:ℝ))]
      rw [one_div]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hN (hband k hk).1) (norm_nonneg _)
  calc
    _ ≤ ‖((1/N:ℝ):ℂ) • v‖ := lp.norm_mono (by norm_num) h
    _ = _ := by
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      ring

/-- Exact isotropic Hermite energy (2|k|+d). -/
def oscillatorWeightDot (d : ℕ) (k : Fin d→ℕ) : ℝ :=
  (2*(∑ i, k i)+d : ℕ)

theorem oscillatorWeight_ge_one_dot (d : ℕ) (hd : 0 < d) (k : Fin d→ℕ) :
    1 ≤ oscillatorWeightDot d k := by
  unfold oscillatorWeightDot
  exact_mod_cast (show 1 ≤ (2*(∑ i, k i)+d : ℕ) by omega)

def oscillatorGraphEmbeddingDot (d : ℕ) (hd : 0 < d) :
    OscillatorCoeffSpaceDot (Fin d→ℕ) →L[ℂ] OscillatorCoeffSpaceDot (Fin d→ℕ) :=
  spectralGraphEmbeddingDot (oscillatorWeightDot d) (oscillatorWeight_ge_one_dot d hd)

theorem oscillatorGraph_unitBand_inverse_dot (d : ℕ) (hd : 0 < d)
    (N : ℝ) (hN : 0 < N) (v : OscillatorCoeffSpaceDot (Fin d→ℕ)) (hv : ‖v‖ ≤ 1)
    (hband : ∀ k, v k ≠ 0 → N ≤ oscillatorWeightDot d k ∧ oscillatorWeightDot d k < 2*N) :
    ‖oscillatorGraphEmbeddingDot d hd v‖ ≤ 1/N := by
  exact (spectralGraphEmbedding_band_bound_dot (oscillatorWeightDot d)
      (oscillatorWeight_ge_one_dot d hd) N hN v hband).trans
    (div_le_div_of_nonneg_right hv hN.le)

#print axioms spectralGraphEmbedding_apply_dot
#print axioms spectralGraphEmbedding_injective_dot
#print axioms spectralGraphEmbedding_range_dot
#print axioms spectralGraphEmbedding_symmetric_dot
#print axioms spectralGraphEmbedding_band_bound_dot
#print axioms oscillatorWeight_ge_one_dot
#print axioms oscillatorGraph_unitBand_inverse_dot

end
end Wigner.SupplementPV

