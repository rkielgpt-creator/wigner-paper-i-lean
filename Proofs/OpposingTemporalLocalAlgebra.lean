module
public import OpposingTemporalLocalControl

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Local
open MeasureTheory Real Set Filter
open scoped ContDiff Interval Topology

variable {ι E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem jet_mul {f g : E → ℝ} {x : E} {n : ℕ} {A B : ℝ}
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

theorem Control.mul {S : Set E} {f g : ι → E → ℝ} (h : Control S f) (k : Control S g) :
    Control S (fun i x => f i x * g i x) := by
  refine ⟨fun i x hx => (h.smooth i x hx).mul (k.smooth i x hx),fun n => ?_⟩
  obtain ⟨A,hA,ha⟩ := h.up n
  obtain ⟨B,hB,hb⟩ := k.up n
  exact ⟨2^n*A*B,by positivity,fun i x hx =>
    jet_mul (h.smooth i x hx) (k.smooth i x hx) (by positivity)
      (fun j hj => ha j hj i x hx) (fun j hj => hb j hj i x hx)⟩

theorem Control.comp {S : Set E} {T : Set F} {g : ι → F → G} {f : ι → E → F}
    (hg : Control T g) (hf : Control S f) (hm : ∀ i, MapsTo (f i) S T) :
    Control S (fun i x => g i (f i x)) := by
  refine ⟨fun i x hx => (hg.smooth i _ (hm i hx)).comp x (hf.smooth i x hx),fun n => ?_⟩
  obtain ⟨A,hA,ha⟩ := hg.up n
  obtain ⟨B,hB,hb⟩ := hf.up n
  refine ⟨n.factorial*A*B^n,by positivity,fun i x hx => ?_⟩
  obtain ⟨s,hs,fs⟩ := (hf.smooth i x hx).contDiffOn (m:=n) (by simp) (by simp)
  obtain ⟨t,ht,gt⟩ := (hg.smooth i _ (hm i hx)).contDiffOn (m:=n) (by simp) (by simp)
  obtain ⟨u,hu,uo,hux⟩ := mem_nhds_iff.mp ht
  obtain ⟨v,hv,vo,hvx⟩ := mem_nhds_iff.mp
    (inter_mem hs ((hf.smooth i x hx).continuousAt (uo.mem_nhds hux)))
  change ‖iteratedFDeriv ℝ n (g i ∘ f i) x‖ ≤ _
  rw [← iteratedFDerivWithin_of_isOpen n vo hvx]
  refine norm_iteratedFDerivWithin_comp_le (gt.mono hu) (fs.mono (hv.trans inter_subset_left))
    (le_refl _) uo.uniqueDiffOn vo.uniqueDiffOn (fun _ h => (hv h).2) hvx ?_ ?_
  · intro j hj
    rw [iteratedFDerivWithin_of_isOpen j uo hux]
    exact ha j hj i _ (hm i hx)
  · intro j hj hj'
    rw [iteratedFDerivWithin_of_isOpen j vo hvx]
    exact (hb j hj' i x hx).trans (le_self_pow₀ hB (by omega))

theorem Control.pull {S : Set E} {T : Set F} {g : ι → F → G} {f : E → F}
    (hg : Control T g) (hS : IsCompact S) (hf : ContDiff ℝ ∞ f) (hm : MapsTo f S T) :
    Control S (fun i x => g i (f x)) :=
  hg.comp (Control.fixed ι hS hf) (fun _ => hm)

end Flandrin.OpposingTemporal.Stationary.Local
