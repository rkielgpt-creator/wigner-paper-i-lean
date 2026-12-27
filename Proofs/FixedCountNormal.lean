module
public import FixedCountMatrix
public import FixedCountBlocks

@[expose] public section

/-!
# Simultaneous normal form for commuting affine convex quadratics

Supplement, Lemma 1.2. The affine coordinate change is x ↦ t + S x.
Its linear part S is a linear equivalence carrying the direct sum of
the two standard symplectic forms to the original one. The counts r
and n of oscillator and remaining pairs may independently be zero.
No assumption on the linear coefficients in the common null space is
needed beyond the polynomial Poisson bracket.
-/

noncomputable section
namespace Flandrin.FixedCount
open Matrix Module
open scoped Matrix

variable {ι : Type*} [Fintype ι]

namespace Pencil
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (P : Pencil ι V)

/-- The abstract version uses the original symplectic form. -/
theorem simultaneous (c : ι → ℝ) :
    ∃ (r n : ℕ) (S : (Pair r × Pair n) ≃ₗ[ℝ] V) (t : V)
      (a : ι → Vec r) (B : ι → Matrix (Fin n) (Fin n) ℝ)
      (d v : ι → Vec n) (c' : ι → ℝ),
      (∀ x y, P.ω (S x) (S y) = pairing x.1 y.1 + pairing x.2 y.2) ∧
      (∀ i k, 0 ≤ a i k) ∧
      (∀ i, (B i).IsSymm ∧ (B i).PosSemidef) ∧
      (∀ i j, B j *ᵥ v i = B i *ᵥ v j ∧ v i ⬝ᵥ d j = v j ⬝ᵥ d i) ∧
      (∀ (i : ι) (x : Pair r) (q p : Vec n), P.polynomial i (c i) (t + S (x,(q,p))) =
        (∑ k, a i k * ((x.1 k)^2 + (x.2 k)^2)) +
        p ⬝ᵥ (B i *ᵥ p) + d i ⬝ᵥ p + v i ⬝ᵥ q + c' i) := by
  obtain ⟨r,⟨U⟩⟩ := P.osc_frame
  obtain ⟨n,⟨L⟩⟩ := P.flat_frame
  obtain ⟨t,_,ht⟩ := P.split_polynomials
  choose a ha he using osc_quadratic U
  let w := fun i => P.F i t + P.u i
  refine ⟨r,n,change U L,t,a,stiffness L,fun i => momentum L (w i),
    fun i => position L (w i),fun i => P.polynomial i (c i) t,
    combined_pair U L,ha,fun i => ⟨stiffness_symmetric L i,stiffness_psd L i⟩,?_,?_⟩
  · intro i j
    constructor
    · apply compatibility_quadratic L (ht i).1 (ht j).1
      rw [map_add, map_add, P.commute j i, P.affine_commute j i]
    · exact compatibility_linear L (ht i).1 (ht j).1 (P.br i j t)
  · intro i x q p
    rw [change_eq, ← add_assoc,
      (ht i).2 _ _ _ (U.eval_mem x) (L.eval_mem (q,p)), he, flat_quadratic,
      flat_linear L (P.F i t + P.u i) (q,p)]
    simp only [w, add_assoc]

end Pencil

/-- Supplement Lemma 1.2 for the literal family xᵀ Aᵢ x + ℓᵢ·x + cᵢ.
PoissonCommute expands to (2 Aᵢ x + ℓᵢ)ᵀ J (2 Aⱼ x + ℓⱼ) = 0 at every x.
The matrix Jc has position-momentum block +I and momentum-position block -I. -/
theorem fc_normal {d : ℕ} (A : ι → Quad d) (l : ι → Phase d) (c : ι → ℝ)
    (ha : ∀ i, (A i).PosSemidef) (hb : PoissonCommute A l) :
    ∃ (r n : ℕ) (S : (Pair r × Pair n) ≃ₗ[ℝ] Phase d) (t : Phase d)
      (a : ι → Vec r) (B : ι → Matrix (Fin n) (Fin n) ℝ)
      (b v : ι → Vec n) (c' : ι → ℝ),
      r + n = d ∧
      (∀ x y, S x ⬝ᵥ (Jc d *ᵥ S y) = pairing x.1 y.1 + pairing x.2 y.2) ∧
      (∀ i k, 0 ≤ a i k) ∧
      (∀ i, (B i).IsSymm ∧ (B i).PosSemidef) ∧
      (∀ i j, B j *ᵥ v i = B i *ᵥ v j ∧ v i ⬝ᵥ b j = v j ⬝ᵥ b i) ∧
      (∀ (i : ι) (x : Pair r) (q p : Vec n),
        affineQuad (A i) (l i) (c i) (t + S (x,(q,p))) =
        (∑ k, a i k * ((x.1 k)^2 + (x.2 k)^2)) +
        p ⬝ᵥ (B i *ᵥ p) + b i ⬝ᵥ p + v i ⬝ᵥ q + c' i) := by
  obtain ⟨r,n,S,t,a,B,b,v,c',hS,hp,hs,hc,hq⟩ := (matrixPencil A l ha hb).simultaneous c
  refine ⟨r,n,S,t,a,B,b,v,c',?_,?_,hp,hs,hc,?_⟩
  · have h := S.finrank_eq
    simp only [Pair,Vec,Phase,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin,
      Fintype.card_sum] at h
    omega
  · intro x y
    rw [← Matrix.toBilin'_apply']
    exact hS x y
  · intro i x q p
    rw [← matrix_polynomial A l ha hb]
    exact hq i x q p

#print axioms Pencil.simultaneous
#print axioms fc_normal
end Flandrin.FixedCount
