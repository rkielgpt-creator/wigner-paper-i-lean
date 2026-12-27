module
public import FixedCountResidual

@[expose] public section

/-! # Integrating the residual multiplier on a single signed rectangle -/
noncomputable section
namespace Flandrin.FixedCount.Difference
open MeasureTheory Set Oscillator
open WignerPaperIFixedEuler.Augmented (rescaledCubic cubicWeight)

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]
variable {s l u : ι → ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem signed_mem (hs : ∀ i, 0 < s i) (h : SignedBox s l u) {y : ι → ℝ}
    (hy : y ∈ Icc l u) (i : ι) : s i ≤ |y i| ∧ |y i| ≤ 2*s i := by
  have hi := hs i
  have hl := hy.1 i
  have hu := hy.2 i
  rcases h i with h|h
  · rw [abs_of_pos (by linarith [h.1] : 0 < y i)]
    exact ⟨h.1.trans hl,hu.trans h.2⟩
  · rw [abs_of_neg (by linarith [h.2] : y i < 0)]
    constructor <;> linarith [h.1,h.2]

omit [DecidableEq ι] in
theorem signed_volume (hs : ∀ i, 0 < s i) (h : SignedBox s l u) :
    volume.real (Icc l u) ≤ ∏ i, s i := by
  rw [measureReal_def,Real.volume_Icc_pi,ENNReal.toReal_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg)
  intro i _
  rw [ENNReal.toReal_ofReal']
  exact max_le (by rcases h i with h|h <;> linarith [h.1,h.2]) (hs i).le

theorem signed_integral_bound (hs : ∀ i, 0 < s i) (h : SignedBox s l u)
    (A Z : Finset ι) (θ : ι → ℝ) {f : (ι → ℝ) → ℂ} {B : ℝ} (hp : 0 ≤ B)
    (hb : ∀ y ∈ Icc l u, ‖processed f A Z y‖ ≤ B) :
    ‖∫ y in Icc l u, residual f A Z θ y‖ ≤ B := by
  have h₀ := Finset.prod_pos (s := Finset.univ) fun i _ => hs i
  refine (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
    (C := B / ∏ i, s i) ?_).trans ?_
  · intro y hy
    have hs' : (∏ i, s i) ≤ ∏ i, |y i| :=
      Finset.prod_le_prod₀ (fun i _ => (hs i).le) (fun i _ => (signed_mem hs h hy i).1)
    rw [residual,norm_mul,linearKernel_norm,div_mul_eq_mul_div,one_mul]
    exact div_le_div₀ hp (hb _ hy) h₀ hs'
  · exact (mul_le_mul_of_nonneg_left (signed_volume hs h) (div_nonneg hp h₀.le)).trans_eq
      (div_mul_cancel₀ _ h₀.ne')

variable {T : ι → ι → ι → ℝ} {E : ρ → ℝ} {a : ρ → ι → ℝ} {U : ι → ℝ}

theorem Normal.small_box (H : Normal T E a U) (hs : ∀ i, 0 < s i) (h : SignedBox s l u)
    (A Z : Finset ι) (θ : ι → ℝ) {j : ι} (hj : j ∈ A) {R : ℝ}
    (hR : 1 ≤ R) (hmax : ∀ i, s i ≤ R) :
    ‖∫ y in Icc l u, residual (multiplier T E a) A Z θ y‖ ≤
      2^Fintype.card ι * (3*((Fintype.card ι:ℝ)^2*((2*R)^2*(2*s j)))) := by
  apply signed_integral_bound hs h A Z θ (by have := hs j;positivity)
  intro y hy
  have hy' := signed_mem hs h hy
  have hv (k : ι) : |y k| ≤ 2*R := (hy' k).2.trans
    (mul_le_mul_of_nonneg_left (hmax k) zero_le_two)
  apply (H.small_difference Z hj (by linarith) hv).trans
  gcongr 4
  exact (hy' j).2

def retain (s : Finset ι) (i : ι) : ℝ := if i ∈ s then 0 else 1

omit [Fintype ι] in
theorem retain_nonneg (s : Finset ι) (i : ι) : 0 ≤ retain s i := by unfold retain;split <;> simp

omit [Fintype ι] in
theorem retain_mask (s : Finset ι) (y : ι → ℝ) : mask s y = retain s * y := by
  ext i
  simp [mask,retain,ite_mul]

theorem masked_scalar (T : ι → ι → ι → ℝ) (E : ρ → ℝ) (a : ρ → ι → ℝ)
    (θ : ι → ℝ) (S : Finset ι) (y : ι → ℝ) :
    linearKernel θ y * multiplier T E a (mask S y) =
      scalar (rescaledCubic (tensorScale (retain S) T)) (rowScale (retain S) a) E θ y := by
  rw [scalar_multiplier,retain_mask]
  have hd : WignerPaperIFixedEuler.Augmented.damping a (retain S*y) =
      WignerPaperIFixedEuler.Augmented.damping (rowScale (retain S) a) y :=
    congrArg Oscillator.Z (rows_scale (retain S) a y)
  have ha := rows_scale (retain S) a y
  unfold multiplier WignerPaperIFixedEuler.Augmented.phase
  rw [hd,cubic_scale]
  have hr : WignerPaperIFixedEuler.Augmented.rowArg a (retain S*y) =
      WignerPaperIFixedEuler.Augmented.rowArg (rowScale (retain S) a) y := ha
  rw [hr]

#print axioms Normal.small_box
end Flandrin.FixedCount.Difference
