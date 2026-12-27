module
public import FixedPacketSeries

@[expose] public section
noncomputable section
namespace Flandrin.FixedCount.FlatData
open Oscillator Complex MeasureTheory
open scoped ComplexInnerProductSpace Matrix ENNReal

variable {ι : Type*} [Fintype ι] {d n : ℕ}
  (D : FlatData ι n) (a : Fin d → ι → ℝ)
  (θ ε M : ι → ℝ)

def modeValue (f : Modes d (FlatSpace n)) (k : Fin d → ℕ) :=
  ∫ t, kernel D.cubic a k θ ε M t • D.U t (f k)

def seriesForm (f g : Modes d (FlatSpace n)) :=
  ∑' k, ⟪g k, D.modeValue a θ ε M f k⟫

theorem series_bound {B : ℝ} (hB : 0 ≤ B) (h : ScalarEstimate ι (Fin d) B)
    (ha : ∀ j i, 0 ≤ a j i) (he : ∀ i, 0 < ε i) (hM : ∀ i, ε i < M i)
    (f g : Modes d (FlatSpace n)) :
    ‖D.seriesForm a θ ε M f g‖ ≤ B * ‖f‖ * ‖g‖ := by
  have bound (k : Fin d → ℕ) : ‖D.modeValue a θ ε M f k‖ ≤ ‖((B:ℂ) • f) k‖ := by
    change _ ≤ ‖(B:ℂ) • f k‖
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hB]
    exact D.kernel_operator_bound h a ha k θ ε M he hM _
  let x : Modes d (FlatSpace n) :=
    ⟨D.modeValue a θ ε M f, ((B:ℂ) • f).memℓp.mono' bound⟩
  have hx : ‖x‖ ≤ ‖(B:ℂ) • f‖ := lp.norm_mono (by norm_num) bound
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hB] at hx
  have eq : D.seriesForm a θ ε M f g = ⟪g,x⟫ := (lp.inner_eq_tsum g x).symm
  rw [eq,mul_comm _ ‖g‖]
  exact (norm_inner_le_norm g x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))

def baseWeight (t : ι → ℝ) : ℂ :=
  (cut ε M).indicator (fun u => exp (↑(θ ⬝ᵥ u) * I) * exp (-↑(D.cubic u) * I) / ↑(∏ i, u i)) t

theorem base_integrable (he : ∀ i, 0 < ε i) : Integrable (D.baseWeight θ ε M) volume := by
  let a₀ : Fin 0 → ι → ℝ := Fin.elim0
  have eq : D.baseWeight θ ε M = kernel D.cubic a₀ 0 θ ε M := by
    funext t
    by_cases h : t ∈ cut ε M <;> simp [baseWeight,kernel,h,core]
  rw [eq]
  exact kernel_integrable D.continuous_cubic _ _ _ _ _ he

theorem kernel_factor (k : Fin d → ℕ) (t : ι → ℝ) :
    kernel D.cubic a k θ ε M t = D.baseWeight θ ε M t * eigen (rows a t) k := by
  by_cases ht : t ∈ cut ε M
  · rw [kernel,baseWeight,Set.indicator_of_mem ht,Set.indicator_of_mem ht]
    unfold core eigen rows
    ring
  · simp [baseWeight,kernel,ht]

def density (f g : Modes d (FlatSpace n)) (k : Fin d → ℕ) (t : ι → ℝ) :=
  ⟪g k,kernel D.cubic a k θ ε M t • D.U t (f k)⟫

theorem density_integrable (he : ∀ i, 0 < ε i)
    (f g : Modes d (FlatSpace n)) (k : Fin d → ℕ) :
    Integrable (D.density a θ ε M f g k) volume := by
  have hi := Transfer.integrable_action D.U D.continuous_U
    (kernel_integrable D.continuous_cubic a k θ ε M he) (f k)
  exact hi.const_inner (g k)

theorem density_bound (f g : Modes d (FlatSpace n)) (k : Fin d → ℕ) (t : ι → ℝ) :
    ‖D.density a θ ε M f g k t‖ ≤ ‖D.baseWeight θ ε M t‖ * (‖g k‖ * ‖f k‖) := by
  rw [density,inner_smul_right,D.kernel_factor,norm_mul,norm_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (mul_le_of_le_one_left (norm_nonneg _) (eigen_le _ _)).trans ?_
  simpa only [LinearIsometryEquiv.norm_map] using norm_inner_le_norm (𝕜 := ℂ) (g k) (D.U t (f k))

theorem series_integral (he : ∀ i, 0 < ε i) (f g : Modes d (FlatSpace n)) :
    D.seriesForm a θ ε M f g = ∫ t, ∑' k, D.density a θ ε M f g k t := by
  have hh : Summable fun k => ‖g k‖ * ‖f k‖ := lp.summable_mul (by
    rw [Real.holderConjugate_iff]; norm_num) g f
  have hi := D.density_integrable a θ ε M he f g
  have hs : Summable fun k => ∫ t, ‖D.density a θ ε M f g k t‖ := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      _ (hh.mul_left (∫ t, ‖D.baseWeight θ ε M t‖))
    intro k
    rw [← integral_mul_const]
    exact integral_mono (hi k).norm ((D.base_integrable θ ε M he).norm.mul_const _)
      (D.density_bound a θ ε M f g k)
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  apply tsum_congr
  intro k
  exact (integral_inner (Transfer.integrable_action D.U D.continuous_U
    (kernel_integrable D.continuous_cubic a k θ ε M he) (f k)) (g k)).symm

#print axioms series_bound
#print axioms series_integral
end Flandrin.FixedCount.FlatData
