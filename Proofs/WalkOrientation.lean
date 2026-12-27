module
public import WalkLaw
public import Mathlib.Analysis.Complex.Isometry

@[expose] public section

/-!
# Orthogonal changes of the walk coordinates

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 18-30 at e006c634.
-/

noncomputable section
namespace Wigner.Walk

/-- Transforming the center and all the samples transforms each alternating step. -/
theorem steps_orthogonal (e : ℂ ≃ₗᵢ[ℝ] ℂ) (c : ℂ) (zs : List ℂ) :
    steps (e c) (zs.map e) = (steps c zs).map e := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.map_cons, steps_cons, ih, List.map_map, Function.comp_def, map_sub, map_neg]

theorem endpointSq_orthogonal (e : ℂ ≃ₗᵢ[ℝ] ℂ) (c : ℂ) (zs : List ℂ) :
    endpointSq (e c) (zs.map e) = endpointSq c zs := by
  rw [endpointSq, endpointSq, steps_orthogonal, ← map_list_sum, e.norm_map]

private theorem wedge_rotation (a : Circle) (v w : ℂ) :
    wedge (rotation a v) (rotation a w) = wedge v w := by
  calc
    _ = Complex.normSq a * wedge v w := by
      simp only [wedge, rotation_apply, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
      ring
    _ = _ := by rw [Circle.normSq_coe, one_mul]

private theorem area_map_of_wedge (e : ℂ ≃ₗᵢ[ℝ] ℂ) (s : ℝ) (vs : List ℂ)
    (h : ∀ v w, wedge (e v) (e w) = s * wedge v w) :
    area (vs.map e) = s * area vs := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons, area_cons, ← map_list_sum, h, ih, area_cons, mul_add, mul_div_assoc]

/-- The isometry determines one sign for all ordered lists of steps. -/
theorem area_orthogonal (e : ℂ ≃ₗᵢ[ℝ] ℂ) :
    (∀ vs : List ℂ, area (vs.map e) = area vs) ∨
    (∀ vs : List ℂ, area (vs.map e) = -area vs) := by
  obtain ⟨a, rfl | rfl⟩ := linear_isometry_complex e
  · left
    intro vs
    rw [area_map_of_wedge _ 1 vs, one_mul]
    intro v w
    rw [wedge_rotation, one_mul]
  · right
    intro vs
    rw [area_map_of_wedge _ (-1) vs, neg_one_mul]
    intro v w
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, wedge_rotation]
    simp [wedge]
    ring

theorem geometry_orthogonal (e : ℂ ≃ₗᵢ[ℝ] ℂ) (k : ℕ) (p : ℂ × (Fin k → ℂ)) :
    geometry k (e p.1, fun i => e (p.2 i)) = geometry k p ∨
    geometry k (e p.1, fun i => e (p.2 i)) = ((geometry k p).1, -(geometry k p).2) := by
  have hmap : List.ofFn (fun i => e (p.2 i)) = (List.ofFn p.2).map e := List.map_ofFn.symm
  simp only [geometry, hmap, endpointSq_orthogonal, steps_orthogonal]
  exact (area_orthogonal e).imp (fun h => Prod.ext rfl (h _)) (fun h => Prod.ext rfl (h _))

#print axioms steps_orthogonal
#print axioms endpointSq_orthogonal
#print axioms area_orthogonal
#print axioms geometry_orthogonal

end Wigner.Walk
