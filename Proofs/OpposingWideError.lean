module
public import OpposingWideOverlap

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap
open Flandrin.OpposingShell Flandrin.InverseCutoff Flandrin.OpposingCutoff.Small
open scoped Real

theorem wide_error_pair {e : ℝ} {H P : PhysOp 4} (hH : transform 4 e H = H) (hP : ‖P‖ ≤ 1) :
    ‖H - (transform 4 e P).comp (H.comp P)‖ ≤ 2*‖H-H.comp P‖ := by
  let Q := transform 4 e P
  have hQ : ‖Q‖ ≤ 1 := (LinearIsometry.norm_map _ _).trans_le hP
  have he : ‖H-Q.comp H‖ = ‖H-H.comp P‖ := by
    rw [← (transform 4 e).norm_map (H-H.comp P),map_sub,transform_comp,hH]
  have h : H-Q.comp (H.comp P) = H-Q.comp H + Q.comp (H-H.comp P) := by
    rw [ContinuousLinearMap.comp_sub]
    abel
  change ‖H-Q.comp (H.comp P)‖ ≤ _
  rw [h,two_mul]
  exact (norm_add_le _ _).trans (add_le_add he.le
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hQ)))

theorem wide_shell_sum {a b R B D : ℝ} {w : ℕ} (ha : 0 < a) (hb : 0 < b) (hR : 0 < R)
    (hw : 2*b ≤ a/2*2^w) (hB : 0 ≤ B)
    (e : ℝ) (I : Finset ℤ) (H : ℤ → PhysOp 4) (h : ∀ i ∈ I, ‖H i‖ ≤ B)
    (hs : ∀ i ∈ I, transform 4 e (H i) = H i)
    (hd : ∑ i ∈ I, ‖H i - (H i).comp (inputWindow a b R i).position‖ ≤ D) :
    ‖∑ i ∈ I, H i‖ ≤ 2*D + ((w:ℝ)+1)*B := by
  let P := fun i => (inputWindow a b R i).position
  let F := fun i => (transform 4 e (P i)).comp ((H i).comp (P i))
  refine (norm_le_norm_sub_add _ (∑ i ∈ I, F i)).trans
    (add_le_add ?_ (wide_shell_synthesis ha hb hR hw hB e I H h))
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun i hi => wide_error_pair (hs i hi) (Cutoff.position_norm (inputWindow a b R i)))).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hd (by norm_num)

#print axioms wide_error_pair
#print axioms wide_shell_sum
end Wigner.Opposing.Tube
