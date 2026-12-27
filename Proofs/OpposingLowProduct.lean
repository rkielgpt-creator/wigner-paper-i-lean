module
public import OpposingLowTools

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Local
open scoped ContDiff Interval Topology

variable {ι E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem complex_mul {f g : E → ℂ} {x : E} {n : ℕ} {A B : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (hA : 0 ≤ A) (ha : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ A)
    (hb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤ 2^n*A*B := by
  obtain ⟨s,hs,fs⟩ := hf.contDiffOn (m:=n) (by simp) (by simp)
  obtain ⟨t,ht,gt⟩ := hg.contDiffOn (m:=n) (by simp) (by simp)
  obtain ⟨u,hu,ho,hx⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  rw [← iteratedFDerivWithin_of_isOpen n ho hx]
  refine (norm_iteratedFDerivWithin_mul_le
    (fs.mono (hu.trans inter_subset_left)) (gt.mono (hu.trans inter_subset_right))
    ho.uniqueDiffOn hx (le_refl _)).trans ?_
  have hsum : (2:ℝ)^n = ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) := by
    rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  rw [hsum,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [iteratedFDerivWithin_of_isOpen i ho hx,iteratedFDerivWithin_of_isOpen (n-i) ho hx]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ha i (by simpa using hi)) (by positivity))
    (hb _ (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)

theorem product {S : Set E} {f g : ι → E → ℂ} (h : Control S f) (k : Control S g) :
    Control S (fun i x => f i x * g i x) := by
  refine ⟨fun i x hx => (h.smooth i x hx).mul (k.smooth i x hx),fun n => ?_⟩
  obtain ⟨A,hA,ha⟩ := h.up n
  obtain ⟨B,hB,hb⟩ := k.up n
  exact ⟨2^n*A*B,by positivity,fun i x hx =>
    complex_mul (h.smooth i x hx) (k.smooth i x hx) (by positivity)
      (fun j hj => ha j hj i x hx) (fun j hj => hb j hj i x hx)⟩

end Flandrin.OpposingTemporal.Stationary.Low
