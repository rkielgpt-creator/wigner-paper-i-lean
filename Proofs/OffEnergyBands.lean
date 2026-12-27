module
public import SupplementGraphPhysical
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! Orthogonal decomposition into the physical dyadic Hermite bands
using finite sums, followed by the full inverse Bargmann expansion. -/

noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV FixedCount.Oscillator Finset Filter
open scoped ComplexInnerProductSpace ENNReal Topology

variable {d : ℕ}

def bandIndex (k : Fin d → ℕ) : ℕ := Nat.log 2 (2*(∑ i, k i)+d)

theorem bandIndex_spec (hd : 0 < d) (k : Fin d → ℕ) :
    (2:ℝ)^(bandIndex k) ≤ oscillatorWeightDot d k ∧
      oscillatorWeightDot d k < 2*(2:ℝ)^(bandIndex k) := by
  let n := 2*(∑ i, k i)+d
  have h₁ : 2^(bandIndex k) ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h₂ : n < 2^(bandIndex k).succ := Nat.lt_pow_succ_log_self (by decide) n
  rw [pow_succ'] at h₂
  change (2:ℝ)^(bandIndex k) ≤ (n:ℝ) ∧ (n:ℝ) < _
  exact_mod_cast And.intro h₁ h₂

def mode (v : PhysicalH d) (k : Fin d → ℕ) :=
  synth d (lp.single 2 k ((synth d).symm v k))

theorem mode_sum (v : PhysicalH d) : HasSum (mode v) v := by
  have h := lp.hasSum_single ENNReal.ofNat_ne_top ((synth d).symm v)
  have hm : HasSum (mode v) (synth d ((synth d).symm v)) :=
    h.map (synth d).toLinearEquiv.toLinearMap (synth d).continuous
  rwa [ContinuousLinearEquiv.apply_symm_apply] at hm

def partialBand (v : PhysicalH d) (s : Finset (Fin d → ℕ)) (i : ℕ) :=
  ∑ k ∈ s with bandIndex k = i, mode v k

theorem partialBand_sum (v : PhysicalH d) (s : Finset (Fin d → ℕ)) :
    ∑ i ∈ s.image bandIndex, partialBand v s i = ∑ k ∈ s, mode v k :=
  sum_fiberwise_of_maps_to (fun _ h => mem_image_of_mem bandIndex h) (mode v)

theorem partialBand_mem (hd : 0 < d) (v : PhysicalH d) (s : Finset (Fin d → ℕ)) (i : ℕ) :
    Band ((2:ℝ)^i) (partialBand v s i) := by
  intro k hk
  suffices he : bandIndex k = i by rw [← he]; exact bandIndex_spec hd k
  by_contra hn
  apply hk
  unfold partialBand
  let L := lp.evalCLM ℂ (fun _ : Fin d → ℕ => ℂ) 2 k
  change L (bargmann d (∑ j ∈ s with bandIndex j = i, mode v j)) = 0
  rw [map_sum,map_sum]
  refine sum_eq_zero fun j hj => ?_
  have hkj : k ≠ j := by
    intro he
    exact hn (he.symm ▸ (mem_filter.mp hj).2)
  change ((synth d).symm (synth d (lp.single 2 j ((synth d).symm v j)))) k = 0
  rw [ContinuousLinearEquiv.symm_apply_apply,lp.single_apply_ne _ _ _ hkj]

theorem Band.orthogonal {v w : PhysicalH d} {i j : ℕ}
    (hv : Band ((2:ℝ)^i) v) (hw : Band ((2:ℝ)^j) w) (hne : i ≠ j) :
    ⟪v,w⟫ = 0 := by
  rw [← (bargmann d).inner_map_map,lp.inner_eq_tsum]
  refine (tsum_congr (g := fun _ => (0:ℂ)) ?_).trans tsum_zero
  intro k
  by_cases hk : bargmann d v k = 0
  · rw [hk,inner_zero_left]
  by_cases hk' : bargmann d w k = 0
  · rw [hk',inner_zero_right]
  have h := hv k hk
  have h' := hw k hk'
  exfalso
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have he : (2:ℝ)^(i+1) ≤ (2:ℝ)^j := pow_le_pow_right₀ (by norm_num) hlt
    rw [pow_succ'] at he
    exact (h.2.trans_le (he.trans h'.1)).false
  · have he : (2:ℝ)^(j+1) ≤ (2:ℝ)^i := pow_le_pow_right₀ (by norm_num) hgt
    rw [pow_succ'] at he
    exact (h'.2.trans_le (he.trans h.1)).false

theorem band_sum_square {v : ℕ → PhysicalH d} (s : Finset ℕ)
    (h : ∀ i, Band ((2:ℝ)^i) (v i)) :
    ‖∑ i ∈ s, v i‖^2 = ∑ i ∈ s, ‖v i‖^2 := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  refine sum_congr rfl fun i hi => ?_
  rw [inner_sum,sum_eq_single_of_mem i hi,real_inner_self_eq_norm_sq]
  intro j _ hji
  rw [physical_real_inner,(h i).orthogonal (h j) hji.symm,Complex.zero_re]

#print axioms partialBand_mem
#print axioms mode_sum
#print axioms band_sum_square
end Flandrin.Graph
