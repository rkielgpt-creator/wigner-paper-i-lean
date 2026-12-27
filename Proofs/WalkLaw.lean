module
public import WalkMean

@[expose] public section

/-!
# The joint geometric walk law
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded
planar team's walk.tex 18-29 at cb87dfbe.
-/
noncomputable section
namespace Wigner.Walk
open MeasureTheory Real

def geometry (k : ℕ) (p : ℂ × (Fin k → ℂ)) : ℝ × ℝ :=
  (endpointSq p.1 (List.ofFn p.2), area (steps p.1 (List.ofFn p.2)))

private lemma continuous_steps (k : ℕ) :
    Continuous (fun p : ℂ × (Fin k → ℂ) => (steps p.1 (List.ofFn p.2)).sum) ∧
    Continuous (fun p : ℂ × (Fin k → ℂ) => area (steps p.1 (List.ofFn p.2))) := by
  induction k with
  | zero => simp [continuous_const]
  | succ k ih =>
    let tail := fun p : ℂ × (Fin (k+1) → ℂ) => (p.1, fun i : Fin k => p.2 i.succ)
    have hc : Continuous tail := by unfold tail; fun_prop
    have h₁ := ih.1.comp hc
    have h₂ := ih.2.comp hc
    simp only [Function.comp_def, tail] at h₁ h₂
    simp_rw [List.ofFn_succ, steps_sum_cons, area_steps_cons]
    unfold wedge
    constructor <;> fun_prop

theorem continuous_geometry (k : ℕ) : Continuous (geometry k) :=
  (((continuous_steps k).1.norm).pow 2).prodMk (continuous_steps k).2

def jointPoints (K : Set ℂ) (k : ℕ) :=
  (uniformPoint K).prod (samples (uniformPoint K) k)

def walkLaw (K : Set ℂ) (k : ℕ) := (jointPoints K k).map (geometry k)

theorem walkLaw_prob {K : Set ℂ} (hK : volume K = ENNReal.ofReal π) (k : ℕ) :
    IsProbabilityMeasure (walkLaw K k) := by
  let _ := uniformPoint_prob hK
  exact (Measure.isProbabilityMeasure_map_iff
    ((continuous_geometry k).measurable.aemeasurable (μ := jointPoints K k))).mpr
      (by unfold jointPoints; infer_instance)

theorem walkLaw_pos (K : Set ℂ) (k : ℕ) : ∀ᵐ z ∂walkLaw K k, 0 ≤ z.1 := by
  apply ae_map_iff ((continuous_geometry k).measurable.aemeasurable)
    (measurableSet_le measurable_const measurable_fst) |>.mpr
  exact ae_of_all _ fun p => endpointSq_nonneg _ _

theorem walkLaw_one (K : Set ℂ) : ∀ᵐ z ∂walkLaw K 1, z.2 = 0 := by
  apply ae_map_iff ((continuous_geometry 1).measurable.aemeasurable)
    (measurableSet_eq_fun measurable_snd measurable_const) |>.mpr
  apply ae_of_all
  intro p
  simp [geometry, List.ofFn_succ, area_steps_cons, wedge]

#print axioms continuous_geometry
#print axioms walkLaw_prob
#print axioms walkLaw_pos
#print axioms walkLaw_one
end Wigner.Walk
