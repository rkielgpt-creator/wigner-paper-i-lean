module
public import OpposingTemporalLemma
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Local
open MeasureTheory Real Set Filter
open scoped ContDiff Interval Topology

variable {ι κ E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Smoothness and uniform jet bounds are only tested at points of S. -/
structure Control (S : Set E) (f : ι → E → F) : Prop where
  smooth : ∀ i, ∀ x ∈ S, ContDiffAt ℝ ∞ (f i) x
  bounds : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ S, ‖iteratedFDeriv ℝ n (f i) x‖ ≤ C

variable {S S' : Set E} {T : Set F} {f g : ι → E → F}

theorem Control.mono (h : Control S f) (hs : S' ⊆ S) : Control S' f := by
  refine ⟨fun i x hx => h.smooth i x (hs hx), fun n => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.bounds n
  exact ⟨C,hC,fun i x hx => hb i x (hs hx)⟩

theorem Control.pre (h : Control S f) (k : κ → ι) : Control S (fun i => f (k i)) := by
  refine ⟨fun i => h.smooth (k i), fun n => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.bounds n
  exact ⟨C,hC,fun i => hb (k i)⟩

theorem Control.fixed (ι : Type) (hS : IsCompact S) {u : E → F} (hu : ContDiff ℝ ∞ u) :
    Control S (fun _ : ι => u) := by
  refine ⟨fun _ x _ => hu.contDiffAt, fun n => ?_⟩
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn
    (hu.continuous_iteratedFDeriv (m:=n) (by simp)).continuousOn
  exact ⟨|C|, abs_nonneg _, fun _ x hx => (hC x hx).trans (le_abs_self _)⟩

theorem Control.const (S : Set E) {u : ι → F} {C : ℝ} (hC : 0 ≤ C) (hu : ∀ i, ‖u i‖ ≤ C) :
    Control S (fun i _ => u i) := by
  refine ⟨fun _ _ _ => contDiffAt_const, fun n => ⟨C,hC,fun i x _ => ?_⟩⟩
  by_cases hn : n = 0
  · rw [hn, norm_iteratedFDeriv_zero]
    exact hu i
  · rw [iteratedFDeriv_const_of_ne hn,Pi.zero_apply,norm_zero]
    exact hC

theorem Control.up (h : Control S f) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k ≤ n, ∀ i, ∀ x ∈ S, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ C := by
  choose B _ hB using h.bounds
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image (Finset.range (n+1)) B
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  exact ⟨max 1 (B k),le_max_left _ _,fun l hl i x hx => (hB l i x hx).trans
    ((hk l (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _))⟩

theorem Control.value (h : Control S f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ S, ‖f i x‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := h.bounds 0
  exact ⟨C,hC,fun i x hx => by simpa only [norm_iteratedFDeriv_zero] using hb i x hx⟩

theorem Control.linear (h : Control S f) (L : F →L[ℝ] G) :
    Control S (fun i x => L (f i x)) := by
  refine ⟨fun i x hx => L.contDiff.contDiffAt.comp x (h.smooth i x hx),fun n => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.bounds n
  exact ⟨‖L‖*C,by positivity,fun i x hx =>
    (L.norm_iteratedFDeriv_comp_left (n:=n) (h.smooth i x hx) (by simp)).trans
      (mul_le_mul_of_nonneg_left (hb i x hx) (norm_nonneg _))⟩

theorem Control.fd (h : Control S f) : Control S (fun i => fderiv ℝ (f i)) := by
  refine ⟨fun i x hx => (h.smooth i x hx).fderiv_right (by simp), fun n => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.bounds (n+1)
  exact ⟨C,hC,fun i x hx => by rw [norm_iteratedFDeriv_fderiv]; exact hb i x hx⟩

theorem Control.dir (h : Control S f) (v : E) :
    Control S (fun i x => fderiv ℝ (f i) x v) :=
  h.fd.linear (ContinuousLinearMap.apply ℝ F v)

theorem Control.der {S : Set ℝ} {f : ι → ℝ → ℝ} (h : Control S f) :
    Control S (fun i => deriv (f i)) := h.dir 1

theorem Control.add (h : Control S f) (k : Control S g) :
    Control S (fun i x => f i x + g i x) := by
  refine ⟨fun i x hx => (h.smooth i x hx).add (k.smooth i x hx),fun n => ?_⟩
  obtain ⟨A,hA,ha⟩ := h.bounds n
  obtain ⟨B,hB,hb⟩ := k.bounds n
  refine ⟨A+B,by positivity,fun i x hx => ?_⟩
  change ‖iteratedFDeriv ℝ n (f i + g i) x‖ ≤ _
  rw [iteratedFDeriv_add_apply ((h.smooth i x hx).of_le (by simp)) ((k.smooth i x hx).of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (ha i x hx) (hb i x hx))

theorem Control.sub (h : Control S f) (k : Control S g) :
    Control S (fun i x => f i x - g i x) := by
  refine ⟨fun i x hx => (h.smooth i x hx).sub (k.smooth i x hx),fun n => ?_⟩
  obtain ⟨A,hA,ha⟩ := h.bounds n
  obtain ⟨B,hB,hb⟩ := k.bounds n
  refine ⟨A+B,by positivity,fun i x hx => ?_⟩
  change ‖iteratedFDeriv ℝ n (f i - g i) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply ((h.smooth i x hx).of_le (by simp)) ((k.smooth i x hx).of_le (by simp))]
  exact (norm_sub_le _ _).trans (add_le_add (ha i x hx) (hb i x hx))

end Flandrin.OpposingTemporal.Stationary.Local
