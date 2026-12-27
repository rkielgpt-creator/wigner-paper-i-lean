module
public import CarrierMoving

@[expose] public section

/-! The finitely many test vectors are chosen before the approximating family.
Convergence on this fixed finite set suffices. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Filter Topology
open scoped ComplexConjugate

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
variable {B : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ}

theorem moving_negative_basis_finite {k : ℕ} (hk : IndexLE B k)
    (hB : ∀ u v, B v u = conj (B u v))
    (hc : Continuous (fun t : E × E => B t.1 t.2)) :
    ∃ n : ℕ, n ≤ k ∧ IndexLE B n ∧ ∃ (e : Fin n → E) (C : ℝ), 0 < C ∧
      ∀ S : ℝ → E → E, (∀ i, Tendsto (fun σ => S σ (e i)) (𝓝[>] 0) (𝓝 (e i))) →
      ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∃ a : Fin n → Fin n → ℂ,
        (∀ i j, ‖a i j‖ ≤ C) ∧ ∀ i j,
        B (∑ r, a i r • S σ (e r)) (∑ r, a j r • S σ (e r)) =
          if i = j then -1 else 0 := by
  classical
  obtain ⟨n,hn,hi,e,C,hC,_,h⟩ := moving_negative_basis_of_dense hk hB hc
    (D := Set.univ) dense_univ (l := 𝓝 (id : E → E)) (fun T u => T u)
    (fun u _ => (continuous_apply u).tendsto (id : E → E))
  refine ⟨n,hn,hi,e,C,hC,?_⟩
  intro S hS
  let T := fun (σ : ℝ) (u : E) => if u ∈ Set.range e then S σ u else u
  have ht : Tendsto T (𝓝[>] 0) (𝓝 (id : E → E)) := by
    apply tendsto_pi_nhds.mpr
    intro u
    by_cases hu : u ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hu
      simpa only [T,ite_eq_left (Set.mem_range_self i),id_eq] using hS i
    · simp only [T,ite_eq_right hu,id_eq]
      exact tendsto_const_nhds
  have he (σ : ℝ) (i : Fin n) : T σ (e i) = S σ (e i) := ite_eq_left (Set.mem_range_self i)
  filter_upwards [ht.eventually h] with σ hσ
  obtain ⟨a,ha,ho⟩ := hσ
  refine ⟨a,ha,?_⟩
  simpa only [he] using ho

#print axioms moving_negative_basis_finite
end Wigner.NegativeCorrection
