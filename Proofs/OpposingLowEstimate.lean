module
public import OpposingLowPhysical
public import OpposingLowPhase

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

open Flandrin.OpposingCutoff Flandrin.OpposingByParts
attribute [local instance] Measure.Subtype.measureSpace
variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {f : ι → Params} {H : ι → Amp}

def Bound (a b : ℝ) (F : ℝ → ℝ → ℂ) (C : ℝ) :=
  ∀ u : energy a b, MemLp (applyKernel F u) 2 ∧ ltwo (applyKernel F u) ≤ C*‖u‖

theorem Bound.mono {F : ℝ → ℝ → ℂ} {C D : ℝ} (h : Bound a b F C) (hd : C ≤ D) :
    Bound a b F D :=
  fun u => ⟨(h u).1,(h u).2.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))⟩

theorem Params.rootM {s : Params} (hv : Valid δ s) :
    √s.M = √s.lambda*s.rho := by
  rw [Params.M,Real.sqrt_mul (zero_le_one.trans hv.lambda),Real.sqrt_sq hv.radial.le]

theorem Chart.pair_bound {s : Params} {F : Amp} {K J : ℝ}
    (h : Chart β a b c d r δ μ A) (hv : Valid δ s)
    (hs : Stationary.interior a b c d (1/2) 2 (entry F))
    (he : estimates a b (1/2) 2 s.lambda 1 s.rho K J
      (temporalPhase (s.alphaZ β) (s.gammaZ β) s.field s.rho) (s.attach β F)) :
    Bound a b (kernel β s F) (max 1 (max K J) * min 1 (√s.M)) := by
  rw [h.kernel_eq hv hs,Params.rootM hv]
  intro u
  obtain ⟨hm,h₁,h₂⟩ := he u
  rw [Real.sqrt_one,mul_one] at h₂
  refine ⟨hm,?_⟩
  rcases le_total (√s.lambda*s.rho) 1 with h₀|h₀
  · rw [min_eq_right h₀]
    exact h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _))
      (mul_nonneg (sqrt_nonneg _) hv.radial.le)) (norm_nonneg _))
  · rw [min_eq_left h₀,mul_one]
    exact h₂.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))

theorem Chart.refined {T : ℝ} (h : Chart β a b c d r δ μ A)
    (hv : ∀ i, Valid δ (f i)) (hc : Cutoffs a b c d H)
    (hd : Data h.setup (fun i => (f i).rho) (fun i => (f i).alphaZ β)
      (fun i => (f i).gammaZ β) (fun i => (f i).field) ε η)
    (hs : Scaled h.setup (fun i => (f i).rho) (fun i => (f i).field) η T) :
    ∃ C, 1 ≤ C ∧ ∀ i, Bound a b (kernel β (f i) (H i)) (C*min 1 (√(f i).M)) := by
  obtain ⟨B,hb⟩ := h.packet hv hc
  obtain ⟨K,J,he⟩ := hd.both hs B
  exact ⟨_,le_max_left _ _,fun i => h.pair_bound (hv i) (hc.support i) (he i _ _ _ (hb i))⟩

theorem Chart.rough_bound (h : Chart β a b c d r δ μ A)
    (hv : ∀ i, Valid δ (f i)) (hc : Cutoffs a b c d H)
    (hd : Data h.setup (fun i => (f i).rho) (fun i => (f i).alphaZ β)
      (fun i => (f i).gammaZ β) (fun i => (f i).field) ε η) :
    ∃ C, 1 ≤ C ∧ ∀ i, Bound a b (kernel β (f i) (H i)) (C*√(f i).M) := by
  obtain ⟨B,hb⟩ := h.packet hv hc
  obtain ⟨K,he⟩ := hd.first B
  refine ⟨max 1 K,le_max_left _ _,fun i => ?_⟩
  rw [h.kernel_eq (hv i) (hc.support i),Params.rootM (hv i)]
  exact Bound.mono (he i _ _ _ (hb i)) (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (mul_nonneg (sqrt_nonneg _) (hv i).radial.le))

/-- One pair of neighborhoods works for all three fixed-angle estimates.
For |g| ≤ G and η ≤ K₀ρ use K = GK₀. -/
theorem fixed_angle (hp : Panel a b c d r) (hb : 1 ≤ β) (hK : 0 ≤ K) :
    ∃ δ₀ r₀, 0 < δ₀ ∧ 0 < r₀ ∧ ∀ (ι : Type) (f : ι → Params) (H : ι → Amp),
      (∀ i, Valid δ₀ (f i)) → Cutoffs a b c d H →
      (∃ C, 1 ≤ C ∧ ∀ i, Bound a b (kernel β (f i) (H i)) (C*√(f i).M)) ∧
      ((∀ i, (f i).rho = 1) →
        ∃ C, 1 ≤ C ∧ ∀ i, Bound a b (kernel β (f i) (H i)) (C*min 1 (√(f i).M))) ∧
      ((∀ i, Tiny K r₀ (f i)) →
        ∃ C, 1 ≤ C ∧ ∀ i, Bound a b (kernel β (f i) (H i)) (C*min 1 (√(f i).M))) := by
  obtain ⟨δ,μ,A,h⟩ := chart_exists hp hb
  obtain ⟨u,hu,hu',hr⟩ := h.rough
  obtain ⟨v,r₀,T,hv,_,hr₀,_,ht⟩ := h.tiny hK
  refine ⟨min u v,r₀,lt_min hu hv,hr₀,?_⟩
  intro ι f H ha hc
  have h₀ := fun i => (ha i).mono (min_le_left _ _)
  have h₁ := fun i => (h₀ i).mono hu'
  have hd := hr ι f h₀
  refine ⟨h.rough_bound h₁ hc hd,fun he => h.refined h₁ hc hd (hd.unit he),?_⟩
  intro hh
  obtain ⟨h₂,h₃⟩ := ht ι f (fun i => (ha i).mono (min_le_right _ _)) hh
  exact h.refined h₁ hc h₂ h₃

#print axioms fixed_angle

end Flandrin.OpposingTemporal.Stationary.Low
