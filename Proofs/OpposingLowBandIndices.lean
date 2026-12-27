module
public import OpposingLowBandWindow

@[expose] public section

/-! At fixed 2i+3j the input scale is M4^(i+j) and the output index
is 3(i+j)−(2i+3j). This permits a square sum on the entire strip
(Mq)²ρ³ ≤ 1, including the endpoint where the mass is of order one. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff

variable {M C B : ℝ}

def bandIndex (p : Triple) := 2*p.1+3*p.2.2
def bandInput (p : Triple) := p.1+p.2.2
def bandScale (p : Params) := p.lambda^2*p.rho^3

theorem band_output_index (p : Triple) : 3*bandInput p-bandIndex p = p.1 := by
  unfold bandInput bandIndex; omega

theorem band_scale_grid (M : ℝ) (p : Triple) :
    bandScale (dyadicParams M p) = M^2 * dyadic (bandIndex p) := by
  unfold bandScale Params.lambda dyadicParams bandIndex dyadic
  dsimp
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),mul_comm 2 p.1,mul_comm 3 p.2.2,zpow_mul,zpow_mul]
  norm_num
  ring

theorem band_input_grid (M : ℝ) (p : Triple) :
    inputScale (dyadicParams M p) = M * 4^bandInput p := by
  have hd (i : ℤ) : dyadic i ^ 2 = (4:ℝ)^i := by
    rw [dyadic,← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast]
    norm_num
  simp only [inputScale,dyadicParams,hd,bandInput,zpow_add₀ (by norm_num : (4:ℝ) ≠ 0)]
  ring

theorem scaled_grid_sum {B : ℝ} (hC : 0 ≤ C)
    (I : Finset ℤ) (hi : ∀ i ∈ I, B * dyadic i ≤ C) :
    ∑ i ∈ I, B * dyadic i ≤ C*gridCost := by
  have := gridCost_pos
  rcases I.eq_empty_or_nonempty with rfl | h
  · rw [Finset.sum_empty]; positivity
  let j := I.max' h
  let f := fun i => i-j
  have hj : B*dyadic j ≤ C := hi _ (I.max'_mem h)
  have hf : Function.Injective f := fun i k h => sub_left_injective h
  have hx := grid_ratio (I.image f) (by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    exact sub_nonpos.mpr (Finset.le_max' I k hk))
  rw [Finset.sum_image hf.injOn] at hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx hC)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hj (dyadic_pos (f i)).le)
  rw [mul_assoc,dyadic,dyadic,dyadic,← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  simp [f]

end Flandrin.OpposingTemporal.Stationary.Low
