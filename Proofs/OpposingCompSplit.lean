module
public import OpposingCompErrors

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

open ContinuousLinearMap Filter

variable {M a b c d x y C : ℝ} {w u : ℕ} {T : Finset Triple} {A : Blocks}

theorem defect_adj (v f : Data ℝ) (M c d : ℝ) (j : ℤ) :
    ⟪posOp (defect M c d j) v,f⟫_ℂ = ⟪v,posOp (defect M c d j) f⟫_ℂ := by
  let m := defect M c d j
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [m.ae_action v,m.ae_action f] with x hv hf
  change ⟪m.action v x,f x⟫_ℂ = ⟪v x,m.action f x⟫_ℂ
  have he : conj (m.value x) = m.value x := by
    simp only [m,defect,energyWindow,Set.indicator]
    split <;> simp
  rw [hv,hf,RCLike.inner_apply',RCLike.inner_apply',map_mul,he]
  ring

theorem partition_block (hi : Input M a b T A) (c d x y : ℝ) {p : Triple}
    (hp : p ∈ T) {n : ℕ} (hn : 1 ≤ n) (v f : positiveEnergy) :
    HasSum (fun k => applyPair (offOp M c d x y k A) p n v f)
      (applyPair A p n v f - (raw M a b c d x y A p n v f + applyPair (defectError M c d A) p n v f)) := by
  let D := posOp (defect M c d p.2.2)
  let H := freqOp (nearBand x y p.1)
  have hh := hi p hp n hn
  rw [input_radial] at hh
  have he : A p n (radial M a b p.2.2 p.1 (H f)) = A p n (H f) := DFunLike.congr_fun hh (H f)

  have h := (((off_resolution x y p.1 (f:Data ℝ)).mapL (A p n)).mapL D).mapL
    (innerSL ℂ (v:Data ℝ))
  change HasSum (fun k => applyPair (offOp M c d x y k A) p n v f)
    ⟪(v:Data ℝ),D (A p n ((f:Data ℝ) - H f))⟫_ℂ at h
  convert h using 1
  symm
  unfold raw
  rw [defect_adj]
  change ⟪(v:Data ℝ),D (A p n ((f:Data ℝ) - H f))⟫_ℂ = ⟪(v:Data ℝ),A p n (f:Data ℝ)⟫_ℂ -
    (⟪(v:Data ℝ),D (A p n (radial M a b p.2.2 p.1 (H f)))⟫_ℂ +
      ⟪(v:Data ℝ),A p n (f:Data ℝ) - D (A p n (f:Data ℝ))⟫_ℂ)
  rw [he,map_sub,map_sub,inner_sub_right,inner_sub_right]
  ring

theorem partition_pair (hi : Input M a b T A) (c d x y : ℝ) (i : ℤ)
    (ℓ : ℕ) (v f : positiveEnergy) :
    HasSum (fun k => orderPair T (applyPair (offOp M c d x y k A)) i ℓ v f)
      (orderPair T (applyPair A) i ℓ v f - (orderPair T (raw M a b c d x y A) i ℓ v f +
        orderPair T (applyPair (defectError M c d A)) i ℓ v f)) := by
  unfold orderPair
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply hasSum_sum
  intro p hp
  exact partition_block hi c d x y (Finset.mem_filter.mp hp).1 (Nat.succ_pos _) v f

end Flandrin.OpposingTemporal.Stationary.Low.Comparable

