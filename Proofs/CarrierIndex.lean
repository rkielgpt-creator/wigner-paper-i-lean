module
public import NegativeCorrection
public import IndexLimit

@[expose] public section

/-!
# The index bound on physical Gram matrices

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the opening argument
of §2 of `2026-12-25-wigner-epigraph-infinite-index-rigidity.md` (308c60df).
The form is linear in its first argument. The test list may be dependent.
A negative-definite compression forces independence of the compressed list.
-/

open scoped ComplexConjugate
open Flandrin

namespace Wigner.NegativeCorrection

variable {E ι : Type*} [AddCommGroup E] [Module ℂ E] [Fintype ι]
variable {B : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ} {k : ℕ}

/-- Pair linear combinations in the two slots with independent coefficients. -/
theorem pair_sums (B : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) (v : ι → E) (c d : ι → ℂ) :
    B (∑ i, c i • v i) (∑ j, d j • v j) =
      ∑ i, ∑ j, c i * conj (d j) * B (v i) (v j) := by
  rw [B.map_sum₂]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, LinearMap.smul_apply]
  simp only [map_sum, map_smulₛₗ,
    smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Strict negativity for coefficient vectors gives both linear independence
and negativity on the span of the physical vectors. -/
theorem negative_gram_span {v : ι → E}
    (h : StrictNegGram (fun i j => B (v i) (v j))) :
    LinearIndependent ℂ v ∧
      ∀ x ∈ Submodule.span ℂ (Set.range v), x ≠ 0 → (B x x).re < 0 := by
  have neg (c : ι → ℂ) (hc : c ≠ 0) :
      (B (∑ i, c i • v i) (∑ i, c i • v i)).re < 0 := by
    rw [pair_sums]
    exact h c hc
  constructor
  · refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    by_contra hi
    have hneg := neg c (fun h0 => hi (congrFun h0 i))
    rw [hc, map_zero, Complex.zero_re] at hneg
    exact lt_irrefl _ hneg
  · intro x hx hx0
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
    exact neg c (fun hc => hx0 (by simp [hc]))

/-- Every finite list of test vectors inherits the upper bound on the
negative index. A violating compression would inject a negative subspace
of dimension `k + 1` into the original test space. -/
theorem IndexLE.gram (hk : IndexLE B k) (v : ι → E) :
    AtMostNegSquares k (fun i j => B (v i) (v j)) := by
  intro C hC
  let w (a : Fin (k + 1)) := ∑ i, C a i • v i
  have heq : gramCongr (fun i j => B (v i) (v j)) C = fun a b => B (w a) (w b) := by
    funext a b
    exact (pair_sums B v (C a) (C b)).symm
  rw [heq] at hC
  obtain ⟨hli, hneg⟩ := negative_gram_span hC
  exact hk w hli hneg

end Wigner.NegativeCorrection
