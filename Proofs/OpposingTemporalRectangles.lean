module
public import OpposingTemporalGraphCompact

@[expose] public section

/-!
A version with all assumptions on explicit physical functions, including
the choice of a fixed enlargement. This also records the small-curvature
criterion in terms of |a_zz|+ρ².
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open Flandrin.OpposingCutoff Flandrin.OpposingByParts
open scoped ContDiff Interval
attribute [local instance] Measure.Subtype.measureSpace

structure Rectangle (a b c d z₀ z₁ c' d' z₀' z₁' μ M ε T R ρ : ℝ)
    (α γ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) : Prop where
  model : Model μ ρ α γ φ
  inclusion : box c d z₀ z₁ ⊆ box c' d' z₀' z₁'
  large : Enlargement α γ φ ρ a b c' d' z₀' z₁' R
  zz : ∀ w ∈ [[a,b]], ∀ z ∈ Icc z₀' z₁', ∀ t ∈ Icc c' d', |curvature α γ ρ z t w| ≤ M
  tt : ∀ w ∈ [[a,b]], ∀ t ∈ Icc c' d', |du (du φ) t w| ≤ ε
  tw : ∀ w ∈ [[a,b]], ∀ t ∈ Icc c' d', |du (dw φ) t w| ≤ T*ρ^2
  curvature_nn : 0 ≤ M
  phase_nn : 0 ≤ ε
  small : M*ε < μ^2
  small_mixed : M*T ≤ μ^2/2

variable {a b c d z₀ z₁ c' d' z₀' z₁' μ M ε N D C B G T R p L ρ : ℝ}
    {α γ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ → ℂ}

theorem temporal_rectangle
    (hr : Rectangle a b c d z₀ z₁ c' d' z₀' z₁' μ M ε T R ρ α γ φ)
    (hp : Physical a b c d z₀ z₁ R N C L p ρ (temporalPhase α γ φ ρ) H)
    (hH : SmoothFamily (entry H))
    (hs : tsupport (Function.uncurry (entry H)) ⊆ Ioo a b ×ˢ box c d z₀ z₁)
    (ha : ∀ w ∈ [[a,b]], Ordinary (box c d z₀ z₁) p w 8 C (entry H))
    (hB : 1 ≤ B) (hG : 0 ≤ G) (hd : 0 ≤ D)
    (hb : ∀ z ∈ Icc z₀' z₁', ∀ w ∈ [[a,b]], graphBounds α γ φ ρ D z w)
    (hg : ∀ x ∈ band R, ∀ w ∈ [[a,b]], regular (box c d z₀ z₁) B 8 (physical α γ φ ρ x w))
    (hF : ∀ x ∈ band R, ∀ w ∈ [[a,b]],
      Ordinary (box c' d' z₀' z₁') 1 w 8 G (rawPhase α γ φ ρ x))
    (f : energy a b) :
    MemLp (applyKernel (original z₀ z₁ L ρ (temporalPhase α γ φ ρ) H) f) 2 ∧
    ltwo (applyKernel (original z₀ z₁ L ρ (temporalPhase α γ φ ρ) H) f) ≤
      uniformCost a b c d z₀ z₁ R N C μ M ε B G D * √p * ‖f‖ :=
  refined_uniform hr.model hp ⟨hr.inclusion,hr.large.contains hr.model,hr.zz,hr.tt,
    hH,hs,hg,ha,hF⟩ hd hb hB hG hr.curvature_nn hr.phase_nn hr.small hr.tw hr.small_mixed f

theorem small_curvature {z t w η A : ℝ}
    (ha : |deriv (deriv α) z| + ρ^2 ≤ η) (hc : |deriv (deriv γ) z| ≤ A)
    (ht : |t| ≤ A) (hw : |w| ≤ A) :
    |curvature α γ ρ z t w| ≤ η*(A+A^2) := by
  have h₀ := (abs_nonneg _).trans hc
  have h₁ := (le_add_of_nonneg_right (sq_nonneg ρ)).trans ha
  have h₂ := (le_add_of_nonneg_left (abs_nonneg _)).trans ha
  have h₃ := mul_le_mul hc h₂ (sq_nonneg _) h₀
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ρ)]
  exact (add_le_add (mul_le_mul h₁ ht (abs_nonneg _) ((sq_nonneg _).trans h₂))
    (mul_le_mul h₃ hw (abs_nonneg _) (mul_nonneg h₀ ((sq_nonneg _).trans h₂)))).trans
    (le_of_eq (by ring))

theorem temporal_fixed_graph
    (hr : Rectangle a b c d z₀ z₁ c' d' z₀' z₁' μ M ε T R ρ α γ φ)
    (N C : ℝ) (hB : 1 ≤ B) (hG : 0 ≤ G)
    (hg : ∀ x ∈ band R, ∀ w ∈ [[a,b]], regular (box c d z₀ z₁) B 8 (physical α γ φ ρ x w))
    (hF : ∀ x ∈ band R, ∀ w ∈ [[a,b]],
      Ordinary (box c' d' z₀' z₁') 1 w 8 G (rawPhase α γ φ ρ x)) :
    ∃ K, ∀ (p L : ℝ) (H : ℝ → ℝ → ℝ → ℂ),
    Physical a b c d z₀ z₁ R N C L p ρ (temporalPhase α γ φ ρ) H →
    SmoothFamily (entry H) →
    tsupport (Function.uncurry (entry H)) ⊆ Ioo a b ×ˢ box c d z₀ z₁ →
    (∀ w ∈ [[a,b]], Ordinary (box c d z₀ z₁) p w 8 C (entry H)) →
    ∀ f : energy a b,
    MemLp (applyKernel (original z₀ z₁ L ρ (temporalPhase α γ φ ρ) H) f) 2 ∧
    ltwo (applyKernel (original z₀ z₁ L ρ (temporalPhase α γ φ ρ) H) f) ≤ K * √p * ‖f‖ := by
  obtain ⟨D,hD,hb⟩ := hr.model.graph_bounds_exist a b z₀' z₁'
  exact ⟨uniformCost a b c d z₀ z₁ R N C μ M ε B G D,
    fun _ _ _ hp hH hs ha => temporal_rectangle hr hp hH hs ha hB hG hD hb hg hF⟩

#print axioms temporal_rectangle
#print axioms temporal_fixed_graph
end Flandrin.OpposingTemporal.Stationary
