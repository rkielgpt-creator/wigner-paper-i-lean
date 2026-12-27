module
public import FixedNormalIntegral
@[expose] public section

/-! The subfamilies in a Boolean expansion are indexed by arbitrary
finite types, including the empty type. -/
noncomputable section
namespace Flandrin.FixedCount
open MeasureTheory Oscillator
variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]

theorem scalar_reindex {B : ℝ} (e : κ ≃ ι) (h : ScalarEstimate κ ρ B) :
    ScalarEstimate ι ρ B := by
  intro T a E ε U h₁ h₂ ht hb ha hE hε hU θ
  let F := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e
  have hf (t : κ → ℝ) (j : κ) : F t (e j) = t j :=
    Equiv.piCongrLeft_apply_apply (fun _ : ι => ℝ) e t j
  have hc : F ⁻¹' cut ε U = cut (ε ∘ e) (U ∘ e) := by
    ext t
    change (∀ i, ε i ≤ |F t i| ∧ |F t i| ≤ U i) ↔ _
    rw [← e.forall_congr_right]
    simp only [hf,cut,Set.mem_ofPred_eq,Function.comp_apply]
  let A (r : ρ) := a r ∘ e
  let P (t : ι → ℝ) := (∑ i, ∑ j, ∑ k, T i j k * t i * t j * t k)/12
  let Q (t : κ → ℝ) := (∑ i, ∑ j, ∑ k, T (e i) (e j) (e k) * t i * t j * t k)/12
  have he (t : κ → ℝ) : scalar P a E θ (F t) = scalar Q A E (θ ∘ e) t := by
    have hd (v : ι → ℝ) : v ⬝ᵥ F t = (v ∘ e) ⬝ᵥ t := by
      unfold dotProduct
      rw [← e.sum_comp]
      simp only [hf,Function.comp_apply]
    have hp : P (F t) = Q t := by
      unfold P Q
      congr 1
      rw [← e.sum_comp]
      apply Finset.sum_congr rfl
      intro i _
      rw [← e.sum_comp]
      apply Finset.sum_congr rfl
      intro j _
      rw [← e.sum_comp]
      simp only [hf]
    have hr : rows a (F t) = rows A t := funext fun i => hd (a i)
    have hm : (∏ i, F t i) = ∏ i, t i := by rw [← e.prod_comp (F t)]; simp only [hf]
    rw [scalar,scalar,hr,hp,hd,hm]
  have hF : MeasurePreserving F volume volume := volume_measurePreserving_piCongrLeft _ e
  rw [← hF.setIntegral_preimage_emb F.measurableEmbedding (scalar P a E θ),hc]
  simp_rw [he]
  exact h (fun i j k => T (e i) (e j) (e k)) A E _ _ (fun i j k => h₁ _ _ _)
    (fun i j k => h₂ _ _ _) (fun i => ht (e i)) (fun i j k => hb (e i) (e j) (e k))
    (fun i j => ha i (e j)) hE (fun i => hε (e i)) (fun i => hU (e i)) (θ ∘ e)

theorem scalar_empty [IsEmpty ι] {B : ℝ} (h : 1 ≤ B) : ScalarEstimate ι ρ B := by
  intro T a E ε U _ _ _ _ _ _ _ _ θ
  have hc : cut ε U = Set.univ := Set.eq_univ_of_forall fun _ i => isEmptyElim i
  rw [hc,Measure.volume_pi_eq_dirac (0 : ι → ℝ),MeasureTheory.setIntegral_univ,integral_dirac]
  simpa [scalar,rows,Ψ,Z,dotProduct] using h

#print axioms scalar_reindex
#print axioms scalar_empty
end Flandrin.FixedCount
