module
public import SupplementGraphPhase

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix
variable {M : Mat d}

theorem omega_pres (hM : M ∈ Matrix.symplecticGroup (Fin d) ℝ) (s t : Phase d) :
    omega (M *ᵥ s) (M *ᵥ t) = omega s t := by
  have he := SymplecticGroup.mem_iff.mp (SymplecticGroup.transpose_mem hM)
  rw [Matrix.transpose_transpose] at he
  change qdot _ _ _ = qdot _ _ _
  rw [←qdot_pullback,paperJ_eq,Matrix.mul_neg,Matrix.neg_mul,he]

def directions (M : Mat d) : (Phase d × Phase d) →ₗ[ℝ] (Phase d × Phase d) where
  toFun p := (p.1 - paperJ d *ᵥ p.2, M *ᵥ p.1 + paperJ d *ᵥ M *ᵥ p.2)
  map_add' := by
    intro p q
    simp only [Prod.fst_add,Prod.snd_add,Matrix.mulVec_add,Prod.mk_add_mk]
    congr 1 <;> abel
  map_smul' := by
    intro c p
    simp only [Prod.smul_fst,Prod.smul_snd,Matrix.mulVec_smul,RingHom.id_apply,
      Prod.smul_mk,smul_sub,smul_add]

theorem directions_surj (hM : M ∈ Matrix.symplecticGroup (Fin d) ℝ) :
    Function.Surjective (directions M) := by
  apply LinearMap.surjective_of_injective
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨s,t⟩ hs
  change (s - paperJ d *ᵥ t, M *ᵥ s + paperJ d *ᵥ M *ᵥ t) = ((0,0) : Phase d × Phase d) at hs
  obtain ⟨ha,hb⟩ := Prod.mk.inj hs
  rw [sub_eq_zero] at ha
  subst s
  have he := omega_pres hM t (paperJ d *ᵥ t)
  rw [eq_neg_of_add_eq_zero_left hb,omega_turn,show omega (M *ᵥ t) (-(paperJ d *ᵥ M *ᵥ t)) =
    -omega (M *ᵥ t) (paperJ d *ᵥ M *ᵥ t) by
      simp [omega,Matrix.mulVec_neg,dotProduct_neg],omega_turn,neg_neg] at he
  have hp : 0 ≤ lengthSq (M *ᵥ t) := by
    rw [length_sum]; exact Finset.sum_nonneg fun _ _ => by positivity
  have hz : lengthSq t = 0 := le_antisymm (by linarith)
    (by rw [length_sum]; exact Finset.sum_nonneg fun _ _ => by positivity)
  have ht : t = 0 := by
    unfold lengthSq dotProduct at hz
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)] at hz
    funext i
    exact mul_self_eq_zero.mp (hz i (Finset.mem_univ i))
  simp [ht]

#print axioms directions_surj
end Flandrin.Graph
