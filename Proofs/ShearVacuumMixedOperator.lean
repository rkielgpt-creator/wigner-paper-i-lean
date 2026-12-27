module
public import ShearVacuumMixedSymbol
@[expose] public section
/-! Passing a uniform undamped bound for an entire frequency integral
to the operator in the two-step inversion. -/
noncomputable section
namespace Flandrin.ShearVacuum
open Complex MeasureTheory FixedCount InverseCutoff
open scoped ComplexInnerProductSpace
variable {d : ℕ} {b σ C : ℝ} {K : ℝ × ℝ → ℂ} {θ : ℝ × ℝ → ℝ × ℝ}

theorem test_operator_bound (A : Operator d) (hC : 0 ≤ C)
    (h : ∀ F G : PhysicalH d, IsSchwartzWave F → IsSchwartzWave G →
      ‖⟪G,A F⟫‖ ≤ C * ‖G‖ * ‖F‖) : ‖A‖ ≤ C := by
  let S := Set.range (testInclusion d)
  have hd : Dense (S ×ˢ S) := (testInclusion_dense d).prod (testInclusion_dense d)
  let T := {p : PhysicalH d × PhysicalH d | ‖⟪p.2,A p.1⟫‖ ≤ C * ‖p.2‖ * ‖p.1‖}
  have hc : IsClosed T := isClosed_le (by fun_prop) (by fun_prop)
  have ht : S ×ˢ S ⊆ T := by
    rintro ⟨F,G⟩ ⟨⟨f,rfl⟩,⟨g,rfl⟩⟩
    exact h _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le hC
  intro F G hF hG
  have hb : ‖⟪G,A F⟫‖ ≤ C * ‖G‖ * ‖F‖ := hc.closure_subset_iff.mpr ht (hd (F,G))
  rw [hF,hG,mul_one,mul_one] at hb
  rw [← inner_conj_symm, RCLike.conj_re]
  exact (re_le_norm _).trans hb

theorem mix_integrable (hb : 0 < b) (hσ : 0 < σ) (hK : Integrable K volume) (hθ : Continuous θ) :
    Integrable (fun p => K p • dampedShearOperator (d:=d) hb hσ (θ p).1 (θ p).2) volume := by
  apply (hK.norm.mul_const (gaussianSymbolCost (d:=d) b σ)).mono'
  · exact hK.aestronglyMeasurable.smul
      ((dampedShearOperator_continuous (d:=d) hb hσ).comp hθ).aestronglyMeasurable
  filter_upwards with p
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (dampedShearOperator_rough_bound hb hσ _ _) (norm_nonneg _)

theorem mix_pair (hb : 0 < b) (hσ : 0 < σ) (hK : Integrable K volume) (hθ : Continuous θ)
    {F G : PhysicalH d} (hF : IsSchwartzWave F) (hG : IsSchwartzWave G) :
    ⟪G,(∫ p, K p • dampedShearOperator (d:=d) hb hσ (θ p).1 (θ p).2) F⟫ =
      weightedForm (mixture θ b σ K) F G := by
  let A := fun p => K p • dampedShearOperator (d:=d) hb hσ (θ p).1 (θ p).2
  have hA : Integrable A := mix_integrable hb hσ hK hθ
  have hEval : Integrable (fun p => A p F) :=
    (ContinuousLinearMap.apply ℂ (PhysicalH d) F).integrable_comp hA
  rw [ContinuousLinearMap.integral_apply hA F,(mixture_Fubini hb hσ.le hK hθ hF hG).2]
  refine ((innerSL ℂ G).integral_comp_comm hEval).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with p
  change ⟪G, K p • dampedShearOperator hb hσ (θ p).1 (θ p).2 F⟫ = _
  rw [inner_smul_right,dampedShearOperator_pair]; rfl

theorem remove_damping_operator (hb : 0 < b) (hσ : 0 < σ) (hK : Integrable K volume) (hθ : Continuous θ)
    (hC : 0 ≤ C) (h : ∀ F G : PhysicalH d, IsSchwartzWave F → IsSchwartzWave G →
      ‖∫ p, K p * weightedForm (dampedShearSymbol b 0 (θ p).1 (θ p).2) F G‖ ≤ C * ‖G‖ * ‖F‖) :
    ‖∫ p, K p • dampedShearOperator (d:=d) hb hσ (θ p).1 (θ p).2‖ ≤ C := by
  have hi : testBound (d:=d) (mixture θ b 0 K) C := by
    intro F G hF hG
    rw [(mixture_Fubini hb le_rfl hK hθ hF hG).2]
    exact h F G hF hG
  apply test_operator_bound _ hC
  intro F G hF hG
  rw [mix_pair hb hσ hK hθ hF hG]
  exact mixture_damping_bound hb hσ hK hθ hi F G hF hG

#print axioms remove_damping_operator
end Flandrin.ShearVacuum
