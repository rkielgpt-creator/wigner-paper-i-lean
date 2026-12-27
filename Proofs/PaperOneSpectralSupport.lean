module
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section

/-!
# The strict negative spectral subspace of a bounded self-adjoint operator

OUR-ADAPTATION of the first paragraph of the proof of Theorem 3.1 in
Ryan Kielhorn's Paper I draft, Wigner-Paper-I-with-proofs.pdf (83 pages,
p.20). This module uses the actual continuous functional calculus on
bounded Hilbert space operators. There is no compactness assumption on
the operator and no eigenvector decomposition.

In the absence of a general Borel spectral measure API, define the
open-negative spectral projection canonically by the support projection
of the continuous negative part T⁻. We prove it has the exact closed
range closure(range T⁻), is an orthogonal reducing projection, has
strictly negative form on every nonzero vector in its range and
nonnegative form on its orthogonal complement, and is uniquely
determined by these reducing sign properties. This is the projection
onto the open interval (-∞,0), including continuous spectrum, with the
zero spectral subspace in the complement. For T=1−A its support is
exactly the positive part of A−1 (the open interval (1,∞)).
-/
noncomputable section
namespace Wigner.PaperOneSpectral
open ContinuousLinearMap Submodule
open scoped InnerProductSpace ComplexOrder CStarAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

local notation "End" => H →L[ℂ] H
local notation "⟪" x "," y "⟫" => inner ℂ x y

/-- Strict positivity holds for a positive bounded operator on every
vector outside its kernel. No positive spectral gap is required. -/
theorem positive_inner_strict_of_apply_ne_zero_dot
    (P : End) (hP : P.IsPositive) (x : H) (hx : P x ≠ 0) :
    0 < (⟪x,P x⟫).re := by
  let S : End := CFC.sqrt P
  have hSpos : S.IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg P)
  have hSadj : S.adjoint = S := hSpos.isSelfAdjoint.adjoint_eq
  have hSq : S * S = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  have hSx : S x ≠ 0 := by
    intro hz
    apply hx
    rw [← hSq, ContinuousLinearMap.mul_def]
    change S (S x) = 0
    rw [hz,map_zero]
  have hq := S.apply_norm_sq_eq_inner_adjoint_right x
  rw [hSadj, ← ContinuousLinearMap.mul_def, hSq] at hq
  change ‖S x‖ ^ 2 = (⟪x,P x⟫).re at hq
  rw [← hq]
  exact pow_pos (norm_pos_iff.mpr hSx) 2

/-- Canonical negative spectral subspace, the support of T⁻. The
orthogonal complement of its kernel is intrinsically closed. -/
abbrev negativeSpectralSpaceDot (T : End) : Submodule ℂ H :=
  (T⁻).kerᗮ

def negativeSpectralProjectionDot (T : End) : End :=
  (negativeSpectralSpaceDot T).starProjection

/-- Exact support of the negative continuous functional calculus.
This is closure of the range, NOT the algebraic range of T⁻. -/
theorem negativeSpectralSpace_eq_rangeClosure_dot (T : End) :
    negativeSpectralSpaceDot T = (T⁻).range.topologicalClosure := by
  have hN : (T⁻ : End).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.negPart_nonneg T)
  unfold negativeSpectralSpaceDot
  rw [ContinuousLinearMap.orthogonal_ker,hN.isSelfAdjoint.adjoint_eq]

theorem negativeSpectralSpace_orthogonal_eq_ker_dot (T : End) :
    (negativeSpectralSpaceDot T)ᗮ = (T⁻).ker := by
  unfold negativeSpectralSpaceDot
  rw [Submodule.orthogonal_orthogonal_eq_closure,
    (ContinuousLinearMap.isClosed_ker (T⁻ : End)).submodule_topologicalClosure_eq]

/-- The range of the nonnegative operator N is orthogonal to its
kernel when N is self-adjoint. -/
theorem negativePart_apply_mem_spectralSpace_dot (T : End) (x : H) :
    (T⁻ : End) x ∈ negativeSpectralSpaceDot T := by
  have hN : (T⁻ : End).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.negPart_nonneg T)
  unfold negativeSpectralSpaceDot
  rw [Submodule.mem_orthogonal]
  intro y hy
  change (T⁻ : End) y = 0 at hy
  rw [← hN.inner_left_eq_inner_right y x,hy,inner_zero_left]

/-- The positive part of T annihilates its negative spectral subspace,
as a consequence of the exact CFC zero product, not an assumed
spectral decomposition. -/
theorem posPart_apply_eq_zero_of_mem_negativeSpace_dot (T : End) {x : H}
    (hx : x ∈ negativeSpectralSpaceDot T) :
    (T⁺ : End) x = 0 := by
  have hP : (T⁺ : End).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.posPart_nonneg T)
  have hNP : (T⁻ : End) * (T⁺ : End) = 0 := CFC.negPart_mul_posPart T
  apply ext_inner_left ℂ
  intro y
  have hy : (T⁺ : End) y ∈ (T⁻ : End).ker := by
    change (T⁻ : End) ((T⁺ : End) y) = 0
    have he := congrArg (fun S : End => S y) hNP
    exact he
  have hOrth := ((T⁻ : End).ker.mem_orthogonal x).mp hx ((T⁺ : End) y) hy
  rw [← hP.inner_left_eq_inner_right y x,hOrth,inner_zero_right]

theorem negativeSpectralSpace_strict_dot (T : End) (hT : IsSelfAdjoint T)
    {x : H} (hx : x ∈ negativeSpectralSpaceDot T) (hx0 : x ≠ 0) :
    (⟪x,T x⟫).re < 0 := by
  have hN : (T⁻ : End).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.negPart_nonneg T)
  have hNx : (T⁻ : End) x ≠ 0 := by
    intro hz
    have hxK : x ∈ (T⁻ : End).ker := hz
    exact hx0 (inner_self_eq_zero.mp
      (((T⁻ : End).ker.mem_orthogonal x).mp hx x hxK))
  have hq := positive_inner_strict_of_apply_ne_zero_dot (T⁻ : End) hN x hNx
  have hPx := posPart_apply_eq_zero_of_mem_negativeSpace_dot T hx
  have hsplit : T x = (T⁺ : End) x - (T⁻ : End) x :=
    congrArg (fun S : End => S x) (CFC.posPart_sub_negPart T hT).symm
  rw [hsplit,hPx,zero_sub,inner_neg_right,Complex.neg_re]
  exact neg_lt_zero.mpr hq

theorem negativeSpectralSpace_complement_nonneg_dot (T : End)
    (hT : IsSelfAdjoint T) {x : H}
    (hx : x ∈ (negativeSpectralSpaceDot T)ᗮ) :
    0 ≤ (⟪x,T x⟫).re := by
  have hP : (T⁺ : End).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.posPart_nonneg T)
  rw [negativeSpectralSpace_orthogonal_eq_ker_dot] at hx
  change (T⁻ : End) x = 0 at hx
  have hsplit : T x = (T⁺ : End) x - (T⁻ : End) x :=
    congrArg (fun S : End => S x) (CFC.posPart_sub_negPart T hT).symm
  rw [hsplit,hx,sub_zero]
  exact hP.re_inner_nonneg_right x

theorem negativeSpectralSpace_invariant_dot (T : End) (hT : IsSelfAdjoint T)
    {x : H} (hx : x ∈ negativeSpectralSpaceDot T) :
    T x ∈ negativeSpectralSpaceDot T := by
  have hp := posPart_apply_eq_zero_of_mem_negativeSpace_dot T hx
  have hsplit : T x = (T⁺ : End) x - (T⁻ : End) x :=
    congrArg (fun S : End => S x) (CFC.posPart_sub_negPart T hT).symm
  rw [hsplit,hp,zero_sub]
  exact (negativeSpectralSpaceDot T).neg_mem (negativePart_apply_mem_spectralSpace_dot T x)

theorem negativeSpectralSpace_complement_invariant_dot (T : End)
    (hT : IsSelfAdjoint T) {x : H}
    (hx : x ∈ (negativeSpectralSpaceDot T)ᗮ) :
    T x ∈ (negativeSpectralSpaceDot T)ᗮ := by
  rw [negativeSpectralSpace_orthogonal_eq_ker_dot] at hx ⊢
  change (T⁻ : End) x = 0 at hx
  have hsplit : T x = (T⁺ : End) x - (T⁻ : End) x :=
    congrArg (fun S : End => S x) (CFC.posPart_sub_negPart T hT).symm
  rw [hsplit,hx,sub_zero]
  change (T⁻ : End) ((T⁺ : End) x) = 0
  exact congrArg (fun S : End => S x) (CFC.negPart_mul_posPart T)

theorem negativeSpectralProjection_range_dot (T : End) :
    (negativeSpectralProjectionDot T).range = negativeSpectralSpaceDot T :=
  Submodule.range_starProjection _

theorem negativeSpectralProjection_ker_dot (T : End) :
    (negativeSpectralProjectionDot T).ker = (negativeSpectralSpaceDot T)ᗮ :=
  Submodule.ker_starProjection _

theorem negativeSpectralProjection_orthogonal_dot (T : End) :
    IsSelfAdjoint (negativeSpectralProjectionDot T) ∧
    IsIdempotentElem (negativeSpectralProjectionDot T) :=
  ⟨isSelfAdjoint_starProjection _,Submodule.isIdempotentElem_starProjection _⟩

/-- The support projection genuinely reduces the operator.
It is not a finite negative subspace selected ad hoc. -/
theorem negativeSpectralProjection_commute_dot (T : End)
    (hT : IsSelfAdjoint T) :
    Commute T (negativeSpectralProjectionDot T) := by
  let E := negativeSpectralSpaceDot T
  let Q : End := E.starProjection
  change T * Q = Q * T
  ext x
  change T (Q x) = Q (T x)
  have hE : Q x ∈ E := E.starProjection_apply_mem x
  have hK : x - Q x ∈ Eᗮ := Submodule.sub_starProjection_mem_orthogonal (K:=E) x
  have hTE : T (Q x) ∈ E := negativeSpectralSpace_invariant_dot T hT hE
  have hTK : T (x-Q x) ∈ Eᗮ :=
    negativeSpectralSpace_complement_invariant_dot T hT hK
  have h1 : Q (T (Q x)) = T (Q x) :=
    (Submodule.starProjection_eq_self_iff (K:=E)).mpr hTE
  have h2 : Q (T (x-Q x)) = 0 := by
    have hh : T (x-Q x) ∈ Q.ker := by
      rw [show Q.ker = Eᗮ from Submodule.ker_starProjection E]
      exact hTK
    exact hh
  have hsum : Q x + (x-Q x) = x := by rw [add_comm,sub_add_cancel]
  calc
    _=Q (T (Q x)) + Q (T (x-Q x)):=by rw [h1,h2,add_zero]
    _=Q (T x):=by rw [← map_add,← map_add,hsum]

/-- Uniqueness of the open-negative spectral subspace by the exact
reducing sign characterization. Any orthogonally complemented
reducing subspace strictly negative on its nonzero vectors and
nonnegative on the orthogonal complement must be this one.
This also identifies the support definition with the usual
spectral projection without a compact-operator hypothesis. -/
theorem negativeSpectralSpace_unique_dot (T : End) (hT : IsSelfAdjoint T)
    (M : Submodule ℂ H) [M.HasOrthogonalProjection]
    (hComm : Commute T M.starProjection)
    (hNeg : ∀ x ∈ M, x ≠ 0 → (⟪x,T x⟫).re < 0)
    (hNonneg : ∀ x ∈ Mᗮ, 0 ≤ (⟪x,T x⟫).re) :
    M = negativeSpectralSpaceDot T := by
  let E := negativeSpectralSpaceDot T
  let N : End := T⁻
  have hNC : Commute N M.starProjection := by
    unfold N
    rw [CFC.negPart_def]
    exact hComm.cfcₙ_real _
  have hMK : Mᗮ ≤ N.ker := by
    intro y hy
    change N y = 0
    by_contra hne
    have hyQ : M.starProjection y = 0 := by
      have hp : y ∈ M.starProjection.ker := by rw [Submodule.ker_starProjection];exact hy
      exact hp
    have hQNy : M.starProjection (N y) = 0 := by
      have hc := congrArg (fun S : End => S y) hNC.eq
      change N (M.starProjection y) = M.starProjection (N y) at hc
      rw [hyQ,map_zero] at hc
      exact hc.symm
    have hNyM : N y ∈ Mᗮ := by
      rw [← Submodule.ker_starProjection M]
      exact hQNy
    have hNyE : N y ∈ E := negativePart_apply_mem_spectralSpace_dot T y
    exact (not_lt_of_ge (hNonneg _ hNyM))
      (negativeSpectralSpace_strict_dot T hT hNyE hne)
  have hEM : E ≤ M := by
    change N.kerᗮ ≤ M
    have h := Submodule.orthogonal_le hMK
    rwa [Submodule.orthogonal_orthogonal] at h
  apply le_antisymm _ hEM
  intro x hx
  let y := E.starProjection x
  have hyE : y ∈ E := E.starProjection_apply_mem x
  have hyM : y ∈ M := hEM hyE
  have hzM : x-y ∈ M := M.sub_mem hx hyM
  have hzK : x-y ∈ Eᗮ := Submodule.sub_starProjection_mem_orthogonal (K:=E) x
  have hz : x-y=0 := by
    by_contra hne
    exact (not_lt_of_ge (negativeSpectralSpace_complement_nonneg_dot T hT hzK))
      (hNeg _ hzM hne)
  rw [← sub_eq_zero.mp hz] at hyE
  exact hyE

/-- The support is zero precisely when T has nonnegative form.
Equality at zero is kept in the complementary subspace. -/
theorem negativeSpectralSpace_eq_bot_iff_dot (T : End) (hT : IsSelfAdjoint T) :
    negativeSpectralSpaceDot T = ⊥ ↔ 0 ≤ T := by
  have hClosed := ContinuousLinearMap.isClosed_ker (T⁻ : End)
  let : CompleteSpace (T⁻ : End).ker := hClosed.completeSpace_coe
  unfold negativeSpectralSpaceDot
  rw [Submodule.orthogonal_eq_bot_iff,← CFC.negPart_eq_zero_iff T hT]
  constructor
  · intro h
    ext x
    have hx : x ∈ (T⁻ : End).ker := by rw [h];trivial
    exact hx
  · intro h
    rw [h]
    ext x
    simp

/-- Open upper-threshold spectral subspace for A, precisely E_A((1,∞)).
The positive part of A−I vanishes on the one-eigenspace. -/
abbrev aboveOneSpectralSpaceDot (A : End) : Submodule ℂ H :=
  negativeSpectralSpaceDot (1-A)

def aboveOneSpectralProjectionDot (A : End) : End :=
  negativeSpectralProjectionDot (1-A)

theorem aboveOneSpectralSpace_eq_positiveSupport_dot (A : End) :
    aboveOneSpectralSpaceDot A = ((A-1)⁺ : End).kerᗮ := by
  unfold aboveOneSpectralSpaceDot negativeSpectralSpaceDot
  rw [← CFC.posPart_neg,neg_sub]

theorem aboveOneSpectralProjection_range_dot (A : End) :
    (aboveOneSpectralProjectionDot A).range = aboveOneSpectralSpaceDot A :=
  negativeSpectralProjection_range_dot _

theorem aboveOneSpectralSpace_eq_bot_iff_dot (A : End) (hA : IsSelfAdjoint A) :
    aboveOneSpectralSpaceDot A = ⊥ ↔ A ≤ 1 := by
  have hT : IsSelfAdjoint (1-A : End) := (IsSelfAdjoint.one _).sub hA
  rw [aboveOneSpectralSpaceDot,negativeSpectralSpace_eq_bot_iff_dot _ hT]
  exact ⟨fun h => ContinuousLinearMap.le_def.mpr
    (ContinuousLinearMap.nonneg_iff_isPositive.mp h),
    fun h => ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.le_def.mp h)⟩

/-- Reduction by A itself, not merely the shifted operator. -/
theorem aboveOneSpectralProjection_commute_dot (A : End) (hA : IsSelfAdjoint A) :
    Commute A (aboveOneSpectralProjectionDot A) := by
  let Q := aboveOneSpectralProjectionDot A
  have hT : IsSelfAdjoint (1-A : End) := (IsSelfAdjoint.one _).sub hA
  have hC : Commute (1-A) Q := negativeSpectralProjection_commute_dot _ hT
  have hh := (Commute.one_left Q).sub_left hC
  simpa only [sub_sub_cancel] using hh

theorem aboveOneSpectralSpace_strict_form_dot (A : End) (hA : IsSelfAdjoint A)
    {x : H} (hx : x ∈ aboveOneSpectralSpaceDot A) (hx0 : x ≠ 0) :
    (⟪x,x⟫).re < (⟪x,A x⟫).re := by
  have hT : IsSelfAdjoint (1-A : End) := (IsSelfAdjoint.one _).sub hA
  have hn := negativeSpectralSpace_strict_dot (1-A) hT hx hx0
  change (⟪x,x-A x⟫).re < 0 at hn
  rw [inner_sub_right,Complex.sub_re] at hn
  exact sub_neg.mp hn

theorem aboveOneSpectralSpace_complement_form_dot (A : End) (hA : IsSelfAdjoint A)
    {x : H} (hx : x ∈ (aboveOneSpectralSpaceDot A)ᗮ) :
    (⟪x,A x⟫).re ≤ (⟪x,x⟫).re := by
  have hT : IsSelfAdjoint (1-A : End) := (IsSelfAdjoint.one _).sub hA
  have hn := negativeSpectralSpace_complement_nonneg_dot (1-A) hT hx
  change 0 ≤ (⟪x,x-A x⟫).re at hn
  rw [inner_sub_right,Complex.sub_re] at hn
  exact sub_nonneg.mp hn

#print axioms positive_inner_strict_of_apply_ne_zero_dot
#print axioms negativeSpectralSpace_eq_rangeClosure_dot
#print axioms negativeSpectralSpace_orthogonal_eq_ker_dot
#print axioms negativePart_apply_mem_spectralSpace_dot
#print axioms posPart_apply_eq_zero_of_mem_negativeSpace_dot
#print axioms negativeSpectralSpace_strict_dot
#print axioms negativeSpectralSpace_complement_nonneg_dot
#print axioms negativeSpectralSpace_invariant_dot
#print axioms negativeSpectralSpace_complement_invariant_dot
#print axioms negativeSpectralProjection_range_dot
#print axioms negativeSpectralProjection_ker_dot
#print axioms negativeSpectralProjection_orthogonal_dot
#print axioms negativeSpectralProjection_commute_dot
#print axioms negativeSpectralSpace_unique_dot
#print axioms negativeSpectralSpace_eq_bot_iff_dot
#print axioms aboveOneSpectralSpace_eq_positiveSupport_dot
#print axioms aboveOneSpectralProjection_range_dot
#print axioms aboveOneSpectralSpace_eq_bot_iff_dot
#print axioms aboveOneSpectralProjection_commute_dot
#print axioms aboveOneSpectralSpace_strict_form_dot
#print axioms aboveOneSpectralSpace_complement_form_dot
end Wigner.PaperOneSpectral
