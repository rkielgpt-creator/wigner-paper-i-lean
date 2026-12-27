module
public import OpposingWideLong

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap
open Flandrin.OpposingShell

def wideRowCost (B D : ℝ) (w m : ℕ) (k : ℤ) : ℝ :=
  (((w:ℝ)+4+2*m)*B + 4*D + k.toNat*((m:ℝ)+2)*B) / dyadic k

theorem wide_row_bound {a b R B D : ℝ} {w m : ℕ} {I : Finset ℤ}
    (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hw : 4*b ≤ a/2*2^w) (k : ℤ) (e : ℝ) (H : ℤ → PhysOp 4)
    (hI : ∀ i ∈ I, 1/2 ≤ R*dyadic i)
    (h : ∀ i ∈ I, ‖H i‖ ≤ B/dyadic k)
    (hs : ∀ i ∈ I, transform 4 e (H i) = H i)
    (hd : ∀ i ∈ I, 4 ≤ R*dyadic i →
      ‖H i - (H i).comp (inputWindow a (b*(1+dyadic k)) R i).position‖ ≤
        D*(2+dyadic k)^m / (R*dyadic i)) :
    ‖∑ i ∈ I, H i‖ ≤ wideRowCost B D w m k := by
  let N := wideThreshold k m
  let S := I.filter (fun i => R*dyadic i < 2^N)
  let T := I.filter (fun i => ¬ R*dyadic i < 2^N)
  have hk := dyadic_pos k
  have h₁ (i) (hi : i ∈ S) : i ∈ I ∧ R*dyadic i < 2^N := Finset.mem_filter.mp hi
  have h₂ (i) (hi : i ∈ T) : i ∈ I ∧ 2^N ≤ R*dyadic i :=
    (Finset.mem_filter.mp hi).imp_right le_of_not_gt
  have hsize : S.card ≤ N+1 := wide_short_count hR
    (fun i hi => hI i (h₁ i hi).1) (fun i hi => (h₁ i hi).2)
  have hshort : ‖∑ i ∈ S, H i‖ ≤ ((N:ℝ)+1)*(B/dyadic k) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i hi => h i (h₁ i hi).1)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) (by positivity)
  have hlong := wide_long_error (m:=m) (R:=R) (I:=T) k hR hD (fun i hi => (h₂ i hi).2)
    (fun i => ‖H i - (H i).comp (inputWindow a (b*(1+dyadic k)) R i).position‖)
    (fun i hi => hd i (h₂ i hi).1 ((wide_threshold_bounds k m).1.trans (h₂ i hi).2))
  have ht := wide_shell_sum ha (by positivity) hR (wide_width hb hw k)
    (div_nonneg hB hk.le) e T H (fun i hi => h i (h₂ i hi).1)
    (fun i hi => hs i (h₂ i hi).1) hlong
  rw [←Finset.sum_filter_add_sum_filter_not I (fun i => R*dyadic i < 2^N)]
  refine (norm_add_le _ _).trans ((add_le_add hshort ht).trans_eq ?_)
  unfold wideRowCost N wideThreshold
  push_cast
  ring

#print axioms wide_row_bound
end Wigner.Opposing.Tube
