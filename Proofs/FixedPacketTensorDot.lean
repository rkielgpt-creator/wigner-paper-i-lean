module
public import FixedPacketFrequencyDot
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Operator.Prod

@[expose] public section

noncomputable section
namespace WignerPaperIFixedPacket
open scoped SchwartzMap ComplexConjugate
open MeasureTheory Filter Set Real Complex
open scoped ContDiff Topology BigOperators

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def tensorCost {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (f : 𝓢(D,ℂ)) (k n : ℕ) : ℝ :=
  2^k * (Finset.Iic (k,n)).sup (fun ij => SchwartzMap.seminorm ℂ ij.1 ij.2) f

theorem tensorCost_nonneg {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (f : 𝓢(D,ℂ)) (k n : ℕ) : 0 ≤ tensorCost f k n := by
  unfold tensorCost
  positivity

theorem tensorCost_bound {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (f : 𝓢(D,ℂ)) (k n i : ℕ) (hi : i ≤ n) (x : D) :
    (1+‖x‖)^k * ‖iteratedFDeriv ℝ i f x‖ ≤ tensorCost f k n := by
  exact SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℂ)
    (m:=(k,n)) le_rfl hi f x

theorem fst_deriv_bound (f : 𝓢(E,ℂ)) (i : ℕ) (x : E×F) :
    ‖iteratedFDeriv ℝ i (fun y : E×F => f y.1) x‖ ≤ ‖iteratedFDeriv ℝ i f x.1‖ := by
  let L := ContinuousLinearMap.fst ℝ E F
  change ‖iteratedFDeriv ℝ i (⇑f ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right (show ContDiff ℝ ∞ (⇑f) from f.smooth') x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_fin]
  change ‖iteratedFDeriv ℝ i f x.1‖ * ‖L‖ ^ i ≤ _
  calc
    _ ≤ ‖iteratedFDeriv ℝ i f x.1‖ * (1:ℝ)^i := by
      gcongr
      exact ContinuousLinearMap.norm_fst_le ℝ E F
    _ = _ := by simp

theorem snd_deriv_bound (g : 𝓢(F,ℂ)) (i : ℕ) (x : E×F) :
    ‖iteratedFDeriv ℝ i (fun y : E×F => g y.2) x‖ ≤ ‖iteratedFDeriv ℝ i g x.2‖ := by
  let L := ContinuousLinearMap.snd ℝ E F
  change ‖iteratedFDeriv ℝ i (⇑g ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right (show ContDiff ℝ ∞ (⇑g) from g.smooth') x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_fin]
  change ‖iteratedFDeriv ℝ i g x.2‖ * ‖L‖ ^ i ≤ _
  calc
    _ ≤ ‖iteratedFDeriv ℝ i g x.2‖ * (1:ℝ)^i := by
      gcongr
      exact ContinuousLinearMap.norm_snd_le ℝ E F
    _ = _ := by simp

theorem tensor_point_bound (f : 𝓢(E,ℂ)) (g : 𝓢(F,ℂ)) (k n : ℕ) (x : E×F) :
    ‖x‖^k * ‖iteratedFDeriv ℝ n (fun y : E×F => f y.1 * g y.2) x‖ ≤
      2^n * tensorCost f k n * tensorCost g k n := by
  have hf : ContDiff ℝ ∞ (fun y:E×F => f y.1) := f.smooth'.comp contDiff_fst
  have hg : ContDiff ℝ ∞ (fun y:E×F => g y.2) := g.smooth'.comp contDiff_snd
  have hprod := norm_iteratedFDeriv_mul_le hf hg x (n:=n) (by simp)
  have hnorm : ‖x‖^k ≤ (1+‖x.1‖)^k * (1+‖x.2‖)^k := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [Prod.norm_def]
    exact max_le (by nlinarith [norm_nonneg x.1, norm_nonneg x.2, mul_nonneg (norm_nonneg x.1) (norm_nonneg x.2)])
      (by nlinarith [norm_nonneg x.1, norm_nonneg x.2, mul_nonneg (norm_nonneg x.1) (norm_nonneg x.2)])
  calc
    _ ≤ ‖x‖^k * ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ) *
      ‖iteratedFDeriv ℝ i (fun y:E×F => f y.1) x‖ *
      ‖iteratedFDeriv ℝ (n-i) (fun y:E×F => g y.2) x‖ :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ) *
      tensorCost f k n * tensorCost g k n := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hin : i ≤ n := Finset.mem_range_succ_iff.mp hi
      calc
        _ ≤ ((1+‖x.1‖)^k * (1+‖x.2‖)^k) * ((n.choose i:ℝ) *
          ‖iteratedFDeriv ℝ i f x.1‖ * ‖iteratedFDeriv ℝ (n-i) g x.2‖) := by
          gcongr
          · exact fst_deriv_bound f i x
          · exact snd_deriv_bound g (n-i) x
        _ = (n.choose i:ℝ) * ((1+‖x.1‖)^k * ‖iteratedFDeriv ℝ i f x.1‖) *
          ((1+‖x.2‖)^k * ‖iteratedFDeriv ℝ (n-i) g x.2‖) := by ring
        _ ≤ _ := by
          gcongr
          · exact mul_nonneg (by positivity) (tensorCost_nonneg f _ _)
          · exact tensorCost_bound f k n i hin x.1
          · exact tensorCost_bound g k n (n-i) (Nat.sub_le _ _) x.2
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
      norm_num

/-- A tensor of Schwartz functions on the actual product vector space. -/
def tensorSchwartz (f : 𝓢(E,ℂ)) (g : 𝓢(F,ℂ)) : 𝓢(E×F,ℂ) where
  toFun x := f x.1 * g x.2
  smooth' := (f.smooth'.comp contDiff_fst).mul (g.smooth'.comp contDiff_snd)
  decay' k n := ⟨2^n * tensorCost f k n * tensorCost g k n, tensor_point_bound f g k n⟩

theorem tensorSchwartz_apply (f : 𝓢(E,ℂ)) (g : 𝓢(F,ℂ)) (x : E×F) :
    tensorSchwartz f g x = f x.1 * g x.2 := rfl

theorem tensorSchwartz_seminorm (f : 𝓢(E,ℂ)) (g : 𝓢(F,ℂ)) (k n : ℕ) :
    SchwartzMap.seminorm ℂ k n (tensorSchwartz f g) ≤
      2^n * tensorCost f k n * tensorCost g k n :=
  SchwartzMap.seminorm_le_bound ℂ k n _ (by have := tensorCost_nonneg f k n; have := tensorCost_nonneg g k n; positivity) (tensor_point_bound f g k n)

theorem tensor_sub (f f' : 𝓢(E,ℂ)) (g g' : 𝓢(F,ℂ)) :
    tensorSchwartz f g - tensorSchwartz f' g' =
      tensorSchwartz (f-f') g + tensorSchwartz f' (g-g') := by
  ext x
  simp only [tensorSchwartz_apply, sub_apply, add_apply]
  ring

theorem tensorCost_continuous {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] (k n : ℕ) :
    Continuous (fun f : 𝓢(D,ℂ) => tensorCost f k n) := by
  unfold tensorCost
  apply continuous_const.mul
  exact (schwartz_withSeminorms ℂ D ℂ).continuous_finsetSup_seminorm _

theorem tensorCost_zero (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D]
    (k n : ℕ) : tensorCost (0 : 𝓢(D,ℂ)) k n = 0 := by
  simp [tensorCost]

theorem tensorSchwartz_tendsto {α : Type*} {l : Filter α}
    {f : α→𝓢(E,ℂ)} {g : α→𝓢(F,ℂ)} {f₀ : 𝓢(E,ℂ)} {g₀ : 𝓢(F,ℂ)}
    (hf : Tendsto f l (𝓝 f₀)) (hg : Tendsto g l (𝓝 g₀)) :
    Tendsto (fun a => tensorSchwartz (f a) (g a)) l (𝓝 (tensorSchwartz f₀ g₀)) := by
  rw [(schwartz_withSeminorms ℂ (E×F) ℂ).tendsto_nhds]
  rintro ⟨k,n⟩ ε hε
  have hf0 : Tendsto (fun a => f a-f₀) l (𝓝 0) := by simpa using hf.sub (tendsto_const_nhds (x := f₀))
  have hg0 : Tendsto (fun a => g a-g₀) l (𝓝 0) := by simpa using hg.sub (tendsto_const_nhds (x := g₀))
  have hb1 : Tendsto (fun a => tensorCost (f a-f₀) k n) l (𝓝 0) := by
    simpa [tensorCost_zero, Function.comp_def] using ((tensorCost_continuous k n).continuousAt.tendsto.comp hf0)
  have hb2 : Tendsto (fun a => tensorCost (g a) k n) l (𝓝 (tensorCost g₀ k n)) :=
    (tensorCost_continuous k n).continuousAt.tendsto.comp hg
  have hb3 : Tendsto (fun a => tensorCost (g a-g₀) k n) l (𝓝 0) := by
    simpa [tensorCost_zero, Function.comp_def] using ((tensorCost_continuous k n).continuousAt.tendsto.comp hg0)
  have hlim : Tendsto (fun a => 2^n * tensorCost (f a-f₀) k n * tensorCost (g a) k n +
      2^n * tensorCost f₀ k n * tensorCost (g a-g₀) k n) l (𝓝 0) := by
    simpa using ((tendsto_const_nhds.mul hb1).mul hb2).add (tendsto_const_nhds.mul hb3)
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with a ha
  rw [SchwartzMap.schwartzSeminormFamily_apply, tensor_sub]
  exact ((map_add_le_add (SchwartzMap.seminorm ℂ k n) _ _).trans
    (add_le_add (tensorSchwartz_seminorm _ _ k n) (tensorSchwartz_seminorm _ _ k n))).trans_lt ha

theorem tensorSchwartz_continuous :
    Continuous (fun p : 𝓢(E,ℂ) × 𝓢(F,ℂ) => tensorSchwartz p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  exact tensorSchwartz_tendsto continuous_fst.continuousAt.tendsto continuous_snd.continuousAt.tendsto

end WignerPaperIFixedPacket
end
