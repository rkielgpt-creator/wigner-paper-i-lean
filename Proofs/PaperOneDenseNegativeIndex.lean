module
public import PaperOneSpectralSupport
public import CarrierIndex
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Topology.NhdsWithin

@[expose] public section

/-!
# Dense form negative index = actual spectral projection rank

OUR-ADAPTATION of the first paragraph of the proof of Theorem 3.1
in Ryan Kielhorn's Paper I draft, p.20. Uses the existing precise
Wigner.NegativeCorrection.IndexLE definition, Flandrin's strict
negative Gram openness, and existing negative_gram_span theorem.
No approximation of infinite-dimensional subspaces, eigenvectors,
or positive lower spectral gap is assumed. A dense linear test-space
map approximates each fixed finite list simultaneously, and the
strict Gram matrix stays negative. Conversely the true negative
spectral projection is injective on every strictly negative subspace.

The bounded operator and equality of the given test-space form to its
bounded-operator pairing are explicit inputs; the cited planar Weyl
boundedness theorem and actual Wigner full-space pairing remain
separate manuscript dependencies.
-/
noncomputable section
namespace Wigner.PaperOneSpectral
open ContinuousLinearMap Submodule Set Filter Topology Flandrin
open Wigner.NegativeCorrection
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

local notation "End" => H →L[ℂ] H
local notation "⟪" x "," y "⟫" => inner ℂ x y

/-- Article's first-slot linear convention, equivalently Lean's
linear-second Hilbert pairing with the two variables exchanged. -/
def hilbertOperatorFormDot (T : End) : H →ₗ[ℂ] H →ₗ⋆[ℂ] ℂ where
  toFun u :=
    { toFun := fun v => ⟪v,T u⟫
      map_add' := by intro v w; exact inner_add_left v w _
      map_smul' := by intro a v; simp [inner_smul_left,smul_eq_mul] }
  map_add' u v := by
    apply LinearMap.ext
    intro w
    change ⟪w,T (u+v)⟫ = ⟪w,T u⟫ + ⟪w,T v⟫
    rw [map_add,inner_add_right]
  map_smul' a u := by
    apply LinearMap.ext
    intro w
    change ⟪w,T (a • u)⟫ = a * ⟪w,T u⟫
    simp [inner_smul_right]

omit [CompleteSpace H] in
@[simp] theorem hilbertOperatorForm_apply_dot (T : End) (u v : H) :
    hilbertOperatorFormDot T u v = ⟪v,T u⟫ := rfl

section Gram
variable {ι : Type*} [Fintype ι]

def hilbertOperatorGramDot (T : End) (v : ι → H) : ι → ι → ℂ :=
  fun i j => hilbertOperatorFormDot T (v i) (v j)

omit [CompleteSpace H] [Fintype ι] in
theorem hilbertOperatorGram_continuous_dot (T : End) :
    Continuous (hilbertOperatorGramDot (ι:=ι) T) := by
  unfold hilbertOperatorGramDot
  change Continuous (fun v : ι → H => fun i j => ⟪v j,T (v i)⟫)
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hi : Continuous (fun v : ι → H => T (v i)) := T.continuous.comp (continuous_apply i)
  exact (continuous_apply j : Continuous (fun v : ι → H => v j)).inner hi

omit [CompleteSpace H] in
theorem hilbertOperatorGram_eval_dot (T : End) (v : ι → H) (c : ι → ℂ) :
    gramEval (hilbertOperatorGramDot T v) c =
      (⟪∑ i, c i • v i,T (∑ i, c i • v i)⟫).re := by
  unfold gramEval hilbertOperatorGramDot
  rw [← pair_sums (hilbertOperatorFormDot T) v c c]
  rfl

/-- An arbitrary finite independent list in the genuine negative
spectral subspace has a strictly negative Gram matrix. No lower
bound on the spectrum of T over the whole range is used. -/
theorem negativeSpace_independent_gram_dot (T : End) (hT : IsSelfAdjoint T)
    (v : ι → negativeSpectralSpaceDot T) (hv : LinearIndependent ℂ v) :
    StrictNegGram (hilbertOperatorGramDot T (fun i => (v i : H))) := by
  intro c hc
  let z : negativeSpectralSpaceDot T := ∑ i, c i • v i
  have hz : z ≠ 0 := by
    intro h0
    apply hc
    funext i
    exact Fintype.linearIndependent_iff.mp hv c h0 i
  have hzH : (z : H) ≠ 0 := by
    intro h0
    exact hz (Subtype.ext h0)
  have hneg := negativeSpectralSpace_strict_dot T hT z.property hzH
  have hzSum : (∑ i, c i • (v i : H)) = (z : H) := by
    unfold z
    simp
  rw [hilbertOperatorGram_eval_dot,hzSum]
  exact hneg

end Gram

section Dense
variable {D : Type*} [AddCommGroup D] [Module ℂ D]
variable (T : H →L[ℂ] H) (j : D →ₗ[ℂ] H)
variable (B : D →ₗ[ℂ] D →ₗ⋆[ℂ] ℂ)
variable (hPair : ∀ (u v : D), B u v = inner ℂ (j v) (T (j u)))
include T j B hPair

/-- The actual orthogonal projection onto the negative spectral
subspace is injective on every strictly negative subspace of the
test form. This uses the full strictly negative span, not just
negativity on the basis vectors. -/
theorem negativeProjection_injOn_strictSpan_dot
    (hT : IsSelfAdjoint T) {ι : Type*} (v : ι → D)
    (hNeg : ∀ x ∈ Submodule.span ℂ (Set.range v), x ≠ 0 → (B x x).re < 0) :
    Set.InjOn (fun x : D => ((negativeSpectralSpaceDot T).orthogonalProjectionOnto (j x) : negativeSpectralSpaceDot T))
      (Submodule.span ℂ (Set.range v) : Set D) := by
  let E := negativeSpectralSpaceDot T
  let L : D →ₗ[ℂ] E := E.orthogonalProjectionOnto.toLinearMap.comp j
  change Set.InjOn L (Submodule.span ℂ (Set.range v) : Set D)
  intro x hx y hy hxy
  by_contra hne
  have hz : x-y ∈ Submodule.span ℂ (Set.range v) :=
    Submodule.sub_mem _ hx hy
  have hLz : L (x-y) = 0 := by rw [map_sub,hxy,sub_self]
  have hPz : E.orthogonalProjectionOnto (j (x-y)) = 0 := hLz
  have hjz : j (x-y) ∈ Eᗮ := (Submodule.orthogonalProjectionOnto_eq_zero_iff (K:=E)).mp hPz
  have hnon := negativeSpectralSpace_complement_nonneg_dot T hT hjz
  have hbad := hNeg (x-y) hz (sub_ne_zero.mpr hne)
  rw [hPair] at hbad
  exact (not_lt_of_ge hnon) hbad

/-- The manuscript's finite negative index bound follows from the
actual dimension bound of the negative spectral range. This
direction does not require density. -/
theorem indexLE_of_negativeSpace_rank_le_dot
    (hT : IsSelfAdjoint T) (k : ℕ)
    (hRank : Module.rank ℂ (negativeSpectralSpaceDot T) ≤ (k : Cardinal)) :
    IndexLE B k := by
  intro v hv hNeg
  let E := negativeSpectralSpaceDot T
  let L : D →ₗ[ℂ] E := E.orthogonalProjectionOnto.toLinearMap.comp j
  have hInj : Set.InjOn L (Submodule.span ℂ (Set.range v) : Set D) :=
    negativeProjection_injOn_strictSpan_dot T j B hPair hT v hNeg
  have hli : LinearIndependent ℂ (L ∘ v) := hv.map_injOn L hInj
  have hLow : ((k+1 : ℕ) : Cardinal) ≤ Module.rank ℂ E :=
    natCast_le_rank_iff.mpr ⟨L ∘ v,hli⟩
  have hLt : (k : Cardinal) < Module.rank ℂ E :=
    Cardinal.natCast_add_one_le_iff.mp (by simpa only [Nat.cast_add,Nat.cast_one] using hLow)
  exact (not_lt_of_ge hRank) hLt

/-- Approximate any fixed finite independent negative spectral
family by a family in the dense test space, preserving full
strict negativity of the common Gram matrix. The constructed family
is genuinely independent and its span strictly negative in B. -/
theorem dense_test_approximates_negativeFamily_dot
    (hT : IsSelfAdjoint T) (hj : DenseRange j)
    {ι : Type*} [Fintype ι]
    (v : ι → negativeSpectralSpaceDot T) (hv : LinearIndependent ℂ v) :
    ∃ u : ι → D, LinearIndependent ℂ u ∧
      ∀ x ∈ Submodule.span ℂ (Set.range u), x ≠ 0 → (B x x).re < 0 := by
  let w : ι → H := fun i => (v i : H)
  have hStrict : StrictNegGram (hilbertOperatorGramDot T w) :=
    negativeSpace_independent_gram_dot T hT v hv
  have hEvent : ∀ᶠ z : ι → H in 𝓝 w,
      StrictNegGram (hilbertOperatorGramDot T z) :=
    (hilbertOperatorGram_continuous_dot (ι:=ι) T).continuousAt.eventually hStrict.eventually
  have hd : DenseRange (fun u : ι → D => fun i => j (u i)) :=
    DenseRange.piMap (fun _ : ι => hj)
  obtain ⟨u,hu⟩ := hd.mem_nhds hEvent
  change StrictNegGram (hilbertOperatorGramDot T (fun i => j (u i))) at hu
  have hB : StrictNegGram (fun i l => B (u i) (u l)) := by
    have heq : (fun i l => B (u i) (u l)) =
        hilbertOperatorGramDot T (fun i => j (u i)) := by
      funext i l
      exact hPair (u i) (u l)
    rw [heq]
    exact hu
  obtain ⟨hInd,hSpan⟩ := negative_gram_span hB
  exact ⟨u,hInd,hSpan⟩

/-- The reverse dimension bound: a rank greater than k supplies
one finite (k+1)-tuple in the negative spectral subspace; density
and open strict Gram negativity contradict the exact IndexLE.
This is the manuscript's finite approximation argument verbatim in
the actual complex Hilbert setting. -/
theorem negativeSpace_rank_le_of_indexLE_dot
    (hT : IsSelfAdjoint T) (hj : DenseRange j) (k : ℕ)
    (hIndex : IndexLE B k) :
    Module.rank ℂ (negativeSpectralSpaceDot T) ≤ (k : Cardinal) := by
  by_contra hbad
  have hLt : (k : Cardinal) < Module.rank ℂ (negativeSpectralSpaceDot T) :=
    lt_of_not_ge hbad
  have hBig : ((k+1 : ℕ) : Cardinal) ≤ Module.rank ℂ (negativeSpectralSpaceDot T) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (Cardinal.natCast_add_one_le_iff.mpr hLt)
  obtain ⟨v,hv⟩ := natCast_le_rank_iff.mp hBig
  obtain ⟨u,hu,hNeg⟩ := dense_test_approximates_negativeFamily_dot T j B hPair hT hj v hv
  exact hIndex u hu hNeg

/-- EXACT finite-bound equality between the negative index on a dense
test form and the true negative spectral projection dimension. The
Cardinal rank formulation is essential: finrank alone is zero on
infinite-dimensional vector spaces. -/
theorem dense_indexLE_iff_negativeProjection_rank_dot
    (hT : IsSelfAdjoint T) (hj : DenseRange j) (k : ℕ) :
    IndexLE B k ↔ Module.rank ℂ (negativeSpectralProjectionDot T).range ≤ (k : Cardinal) := by
  rw [negativeSpectralProjection_range_dot]
  exact ⟨negativeSpace_rank_le_of_indexLE_dot T j B hPair hT hj k,
    indexLE_of_negativeSpace_rank_le_dot T j B hPair hT k⟩

/-- Thus the paper's infinite negative index (no finite upper bound)
is EXACTLY infinite dimension of the actual negative projection
range. It does not say there are infinitely many eigenvalues. -/
theorem dense_no_finite_index_iff_infinite_projection_dot
    (hT : IsSelfAdjoint T) (hj : DenseRange j) :
    (∀ k : ℕ, ¬ IndexLE B k) ↔
      ¬ Module.Finite ℂ (negativeSpectralProjectionDot T).range := by
  let E := (negativeSpectralProjectionDot T).range
  constructor
  · intro hNo hFin
    let : Module.Finite ℂ E := hFin
    have hR : Module.rank ℂ E ≤ (Module.finrank ℂ E : Cardinal) := by
      rw [Module.finrank_eq_rank]
    exact hNo (Module.finrank ℂ E) ((dense_indexLE_iff_negativeProjection_rank_dot
      T j B hPair hT hj _).mpr hR)
  · intro hInf k hk
    have hr : Module.rank ℂ E ≤ (k : Cardinal) :=
      (dense_indexLE_iff_negativeProjection_rank_dot T j B hPair hT hj k).mp hk
    exact hInf (Module.rank_lt_aleph0_iff.mp
      (lt_of_le_of_lt hr Cardinal.natCast_lt_aleph0))

/-- In the finite-dimensional case, the exact integer count agrees
with ordinary finrank. This is not used in the infinite case. -/
theorem dense_indexLE_iff_negativeProjection_finrank_dot
    (hT : IsSelfAdjoint T) (hj : DenseRange j)
    [Module.Finite ℂ (negativeSpectralProjectionDot T).range] (k : ℕ) :
    IndexLE B k ↔ Module.finrank ℂ (negativeSpectralProjectionDot T).range ≤ k := by
  rw [dense_indexLE_iff_negativeProjection_rank_dot T j B hPair hT hj k,
    ← Module.finrank_eq_rank]
  exact Nat.cast_le

/-- Index zero is nonnegativity of the bounded operator itself. -/
theorem dense_indexZero_iff_operator_nonneg_dot
    (hT : IsSelfAdjoint T) (hj : DenseRange j) :
    IndexLE B 0 ↔ 0 ≤ T := by
  rw [dense_indexLE_iff_negativeProjection_rank_dot T j B hPair hT hj 0,
    negativeSpectralProjection_range_dot,Nat.cast_zero,nonpos_iff_eq_zero,
    Submodule.rank_eq_zero,negativeSpectralSpace_eq_bot_iff_dot _ hT]

end Dense

#print axioms hilbertOperatorForm_apply_dot
#print axioms hilbertOperatorGram_continuous_dot
#print axioms hilbertOperatorGram_eval_dot
#print axioms negativeSpace_independent_gram_dot
#print axioms negativeProjection_injOn_strictSpan_dot
#print axioms indexLE_of_negativeSpace_rank_le_dot
#print axioms dense_test_approximates_negativeFamily_dot
#print axioms negativeSpace_rank_le_of_indexLE_dot
#print axioms dense_indexLE_iff_negativeProjection_rank_dot
#print axioms dense_no_finite_index_iff_infinite_projection_dot
#print axioms dense_indexLE_iff_negativeProjection_finrank_dot
#print axioms dense_indexZero_iff_operator_nonneg_dot
end Wigner.PaperOneSpectral
