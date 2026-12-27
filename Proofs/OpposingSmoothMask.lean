module
public import OpposingMaskBound

@[expose] public section
noncomputable section
namespace Flandrin.OpposingGlobal
open MeasureTheory Set Wigner.Opposing.Tube Flandrin.InverseCutoff
open scoped Real ContDiff

/-- This detuning coordinate is τγ on τ ≠ 0 and extends smoothly to τ = 0. -/
def detuningProduct (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.2^2/4-1-shearB ε*p.1^2)/(2*shearB ε)

theorem detuningProduct_eq (ε : ℝ) {p : ℝ × ℝ} (hp : p.1 ≠ 0) :
    detuningProduct ε p = p.1 * gamma (shearB ε) p.1 p.2 := by
  have hb := paperB_pos ε
  unfold detuningProduct gamma
  field_simp

/-- Three copies of the same fixed bump provide the lower and upper
temporal cutoffs and a cutoff in the detuning product. -/
def smoothWindow (ε R a c : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - centeredBump 2 (by norm_num) (R*p.1)) *
  centeredBump 2 (by norm_num) (p.1/(a*√R)) *
  centeredBump 2 (by norm_num) (detuningProduct ε p / c)

theorem smoothWindow_contDiff (ε R a c : ℝ) : ContDiff ℝ ∞ (smoothWindow ε R a c) := by
  unfold smoothWindow detuningProduct
  refine ContDiff.mul (ContDiff.mul (contDiff_const.sub ?_) ?_) ?_
  all_goals
    refine (centeredBump 2 (by norm_num)).contDiff.comp ?_
    fun_prop

theorem smoothWindow_range (ε R a c : ℝ) (p : ℝ × ℝ) :
    smoothWindow ε R a c p ∈ Icc (0:ℝ) 1 := by
  let w := centeredBump 2 (by norm_num)
  have h (x : ℝ) : w x ∈ Icc (0:ℝ) 1 := ⟨w.nonneg,w.le_one⟩
  have h' (x : ℝ) : 1-w x ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (h x).2,sub_le_self _ (h x).1⟩
  have mul {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
      x*y ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩
  exact mul (mul (h' _) (h _)) (h _)

theorem smoothWindow_plateau {ε R a c : ℝ} (hr : 0 < R) (ha : 0 < a) (hc : 0 < c)
    {p : ℝ × ℝ} (hp : p ∈ criticalRegion ε R a c) :
    smoothWindow ε R a c p = 1 := by
  obtain ⟨ht,_,hu,hg⟩ := (criticalRegion_mem _ _ _ _ _).mp hp
  have ht' : 0 < p.1 := lt_trans (by positivity) ht
  have h₁ : 2 ≤ |R * p.1| := by
    rw [abs_of_pos (by positivity),mul_comm]
    rw [← div_eq_mul_inv] at ht
    exact ((div_lt_iff₀ hr).mp ht).le
  have h₂ : |p.1 / (a*√R)| ≤ 2/2 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < a * √R),div_self (by norm_num : (2:ℝ)≠0)]
    exact (div_le_one (by positivity)).mpr hu.le
  have h₃ : |detuningProduct ε p / c| ≤ 2/2 := by
    rw [abs_div,abs_of_pos hc,detuningProduct_eq _ ht'.ne',abs_mul,
      div_self (by norm_num : (2:ℝ)≠0)]
    exact (div_le_one hc).mpr hg.le
  unfold smoothWindow
  rw [centeredBump_zero _ _ h₁,centeredBump_one _ _ h₂,centeredBump_one _ _ h₃,
    sub_zero,one_mul,one_mul]

#print axioms detuningProduct_eq
#print axioms smoothWindow_contDiff
#print axioms smoothWindow_range
#print axioms smoothWindow_plateau
end Flandrin.OpposingGlobal
