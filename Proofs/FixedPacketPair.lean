module
public import FixedModeBound
public import FixedCountMidpoint

@[expose] public section
noncomputable section
namespace Flandrin.FixedCount.FlatData
open Oscillator Complex MeasureTheory
open scoped ComplexInnerProductSpace Matrix SchwartzMap

variable {ι : Type*} [Fintype ι] {d n : ℕ}
  (D : FlatData ι n) (a : Fin d → ι → ℝ)
  (θ ε M : ι → ℝ)

def pvWeight (θ ε M t : ι → ℝ) :=
  (cut ε M).indicator (fun u => exp (↑(θ ⬝ᵥ u) * I) / ↑(∏ i, u i)) t

def productPair (z w : Fin d → ℂ) (f g : 𝓢(Vec n,ℂ)) (t : ι → ℝ) :=
  (∫ x, Complex.exp (↑(quadraticWindow (rows a t) x) * I) *
      wignerPhase (packetLp z) (packetLp w) x ∂phaseVolume d) *
  (∫ q : Vec n, ∫ p : Vec n, exp (↑(D.energy t q - D.shift t ⬝ᵥ p) * I) *
      wignerN f g q p)

theorem density_sum (f g : Modes d (FlatSpace n)) (t : ι → ℝ) :
    Summable (fun k => D.density a θ ε M f g k t) := by
  have hs : Summable fun k => ‖g k‖ * ‖f k‖ := lp.summable_mul (by
    rw [Real.holderConjugate_iff]; norm_num) g f
  exact Summable.of_norm_bounded (hs.mul_left ‖D.baseWeight θ ε M t‖)
    (fun k => D.density_bound a θ ε M f g k t)

theorem product_pair_series (z w : Fin d → ℂ) (f g : 𝓢(Vec n,ℂ)) (t : ι → ℝ) :
    HasSum (fun k => D.density a θ ε M
      (packetModes z (f.toLp 2)) (packetModes w (g.toLp 2)) k t)
      (pvWeight θ ε M t * D.productPair a z w f g t) := by
  apply (D.density_sum a θ ε M _ _ t).hasSum_iff.mpr
  rw [productPair,physical_multiplier,D.wignerN_midpoint]
  have h := packet_pair_series (rows a t) z w (f.toLp 2 volume) (g.toLp 2 volume) (D.U t)
  have he : pvWeight θ ε M t * exp (-↑(D.cubic t)*I) = D.baseWeight θ ε M t := by
    by_cases ht : t ∈ cut ε M
    · rw [pvWeight,baseWeight,Set.indicator_of_mem ht,Set.indicator_of_mem ht]
      ring
    · simp [baseWeight,pvWeight,ht]
  rw [show ∀ (a b c d : ℂ), a*(b*(c*d)) = (a*c)*(b*d) by intros; ring,he,h,← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [density,inner_smul_right,D.kernel_factor,mul_assoc]

theorem packet_sum_series {α β : Type*} [Fintype α] [Fintype β]
    (z : α → Fin d → ℂ) (w : β → Fin d → ℂ) (f : α → 𝓢(Vec n,ℂ)) (g : β → 𝓢(Vec n,ℂ))
    (t : ι → ℝ) :
    (∑' k, D.density a θ ε M
      (∑ i, packetModes (z i) ((f i).toLp 2)) (∑ j, packetModes (w j) ((g j).toLp 2)) k t) =
      pvWeight θ ε M t * ∑ i, ∑ j, D.productPair a (z i) (w j) (f i) (g j) t := by
  let F (i : α) (j : β) (k : Fin d → ℕ) :=
    D.density a θ ε M (packetModes (z i) ((f i).toLp 2)) (packetModes (w j) ((g j).toLp 2)) k t
  let A (i : α) (j : β) := pvWeight θ ε M t * D.productPair a (z i) (w j) (f i) (g j) t
  have h : HasSum (fun k => ∑ i, ∑ j, F i j k) (∑ i, ∑ j, A i j) := by
    apply hasSum_sum
    intro i _
    exact hasSum_sum (f := F i) (a := A i) (fun j _ =>
      D.product_pair_series a θ ε M (z i) (w j) (f i) (g j) t)
  simp only [Finset.mul_sum]
  refine Eq.trans (tsum_congr fun k => ?_) h.tsum_eq
  simp only [F,density,FunLike.coe_sum,Finset.sum_apply,map_sum,Finset.smul_sum,inner_sum,sum_inner]

theorem packet_truncation_bound {α β : Type*} [Fintype α] [Fintype β]
    {B : ℝ} (hB : 0 ≤ B) (h : ScalarEstimate ι (Fin d) B)
    (ha : ∀ j i, 0 ≤ a j i) (he : ∀ i, 0 < ε i) (hM : ∀ i, ε i < M i)
    (z : α → Fin d → ℂ) (w : β → Fin d → ℂ) (f : α → 𝓢(Vec n,ℂ)) (g : β → 𝓢(Vec n,ℂ)) :
    ‖∫ t, pvWeight θ ε M t * ∑ i, ∑ j, D.productPair a (z i) (w j) (f i) (g j) t‖ ≤
      B * ‖∑ i, packetModes (z i) ((f i).toLp 2 volume)‖ *
        ‖∑ j, packetModes (w j) ((g j).toLp 2 volume)‖ := by
  have ht := D.series_bound a θ ε M hB h ha he hM
    (∑ i, packetModes (z i) ((f i).toLp 2 volume))
    (∑ j, packetModes (w j) ((g j).toLp 2 volume))
  rw [D.series_integral a θ ε M he] at ht
  simp_rw [D.packet_sum_series a θ ε M z w f g] at ht
  exact ht

#print axioms product_pair_series
#print axioms packet_sum_series
#print axioms packet_truncation_bound
end Flandrin.FixedCount.FlatData
