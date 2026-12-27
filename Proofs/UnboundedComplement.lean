module
public import SchwartzSubgraph

@[expose] public section

/-!
# Complementary forms for arbitrary planar sets

The private sesquilinear construction from SchwartzSubgraph is used
here with a general set in place of the strict subgraph. The restricted
epigraph has complementary fibers equal to the whole line outside D.
-/

noncomputable section
open MeasureTheory Wigner.Fock
open scoped ComplexConjugate SchwartzMap

namespace Wigner.NegativeCorrection

def generalPairing (s : Set ℂ) (u v : 𝓢(ℝ, ℂ)) : ℂ :=
  ∫ z in s, wignerLp 1 (u.toLp 2) (v.toLp 2) z

private theorem generalPairing_swap (s : Set ℂ) (u v : 𝓢(ℝ, ℂ)) :
    generalPairing s v u = conj (generalPairing s u v) := by
  unfold generalPairing
  simp_rw [wignerLp_swap 1 (u.toLp 2) (v.toLp 2)]
  exact integral_conj

private theorem generalPairing_add (s : Set ℂ) (u v w : 𝓢(ℝ, ℂ)) :
    generalPairing s (u + v) w = generalPairing s u w + generalPairing s v w := by
  unfold generalPairing
  rw [← integral_add (plane_wigner_integrable one_pos u w).integrableOn
    (plane_wigner_integrable one_pos v w).integrableOn]
  apply integral_congr_ae
  filter_upwards with z
  rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_add]
  simp only [SchwartzMap.toLpCLM_apply, wignerLp_inner, inner_add_right, mul_add]

private theorem generalPairing_smul (s : Set ℂ) (a : ℂ) (u v : 𝓢(ℝ, ℂ)) :
    generalPairing s (a • u) v = a * generalPairing s u v := by
  unfold generalPairing
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_smul, SchwartzMap.toLpCLM_apply]
  simp only [wignerLp_inner, inner_smul_right, mul_left_comm]

def generalRegionForm (s : Set ℂ) : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) →ₗ⋆[ℂ] ℂ where
  toFun u :=
    { toFun := generalPairing s u
      map_add' := fun v w => by
        rw [generalPairing_swap s (v + w) u, generalPairing_add, map_add,
          generalPairing_swap s v u, generalPairing_swap s w u]
      map_smul' := fun a v => by
        rw [generalPairing_swap s (a • v) u, generalPairing_smul, map_mul, generalPairing_swap s v u, smul_eq_mul] }
  map_add' u v := by
    apply LinearMap.ext
    exact fun w => generalPairing_add s u v w
  map_smul' a u := by
    apply LinearMap.ext
    exact fun v => generalPairing_smul s a u v

def complementRegionForm (K : Set ℂ) : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) →ₗ⋆[ℂ] ℂ :=
  generalRegionForm Kᶜ

theorem complementRegionForm_apply (K : Set ℂ) (u v : 𝓢(ℝ,ℂ)) :
    complementRegionForm K u v = ∫ z in Kᶜ, wignerLp 1 (u.toLp 2) (v.toLp 2) z :=
  rfl

theorem complementRegionForm_hermitian (K : Set ℂ) (u v : 𝓢(ℝ,ℂ)) :
    complementRegionForm K v u = conj (complementRegionForm K u v) :=
  generalPairing_swap _ u v

theorem complementRegionForm_epigraph (f : ℝ → ℝ) :
    complementRegionForm {z : ℂ | f z.re ≤ z.im} = subgraphForm f := by
  ext u v
  rw [complementRegionForm_apply, subgraphForm_apply]
  simp only [Set.compl_ofPred, not_le]

theorem complementRegionForm_restricted (D : Set ℝ) (f : ℝ → ℝ) (u v : 𝓢(ℝ,ℂ)) :
    complementRegionForm {z : ℂ | z.re ∈ D ∧ f z.re ≤ z.im} u v =
      ∫ z in {z : ℂ | z.re ∉ D ∨ z.im < f z.re}, wignerLp 1 (u.toLp 2) (v.toLp 2) z := by
  have hs : {z : ℂ | z.re ∈ D ∧ f z.re ≤ z.im}ᶜ =
      {z : ℂ | z.re ∉ D ∨ z.im < f z.re} := by
    ext z
    change ¬ (z.re ∈ D ∧ f z.re ≤ z.im) ↔ z.re ∉ D ∨ z.im < f z.re
    rw [not_and_or,not_le]
  rw [complementRegionForm_apply,hs]

#print axioms complementRegionForm_apply
#print axioms complementRegionForm_hermitian
#print axioms complementRegionForm_epigraph
#print axioms complementRegionForm_restricted
end Wigner.NegativeCorrection
