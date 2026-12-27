module
public import WignerSupplementOneParameterPureLinearMaxFrameDot
public import WignerSupplementOneParameterIntrinsicCompactWordBodyCoverDot
public import Mathlib.Analysis.Normed.Group.Constructions

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Matrix Set Module
open scoped Matrix BigOperators

/-- Linear synthesis for any finite selected collection of original
vectors. The coordinate dimension is not assumed equal to an ambient
dimension. -/
def oneParamFrameSynthesisDot {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (v : I → V) {n : ℕ} (pick : Fin n → I) : (Fin n→ℝ) →ₗ[ℝ] V where
  toFun z := ∑ j : Fin n,z j • v (pick j)
  map_add' z w := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c z := by simp only [Pi.smul_apply,smul_eq_mul,smul_smul,Finset.smul_sum,RingHom.id_apply]

theorem oneParamLinear_frame_synthesis_coordinate_dot {I L : Type*}
    [AddCommGroup L] [Module ℝ L] {n : ℕ}
    (b : Basis (Fin n) ℝ L) (v : I → L) (pick : Fin n → I)
    (z : Fin n→ℝ) (i : Fin n) :
    b.repr (oneParamFrameSynthesisDot v pick z) i =
      (oneParamLinearFrameMatrixDot b v pick *ᵥ z) i := by
  change b.repr (∑ j : Fin n,z j • v (pick j)) i = _
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,
    Matrix.mulVec_apply_eq_sum,oneParamLinearFrameMatrixDot,Basis.toMatrix_apply,mul_comm]

theorem oneParamLinear_frame_synthesis_reconstruct_dot {I L : Type*}
    [AddCommGroup L] [Module ℝ L] {n : ℕ}
    (b : Basis (Fin n) ℝ L) (v : I → L) (pick : Fin n → I)
    (hn : (oneParamLinearFrameMatrixDot b v pick).det ≠ 0) (x : L) :
    oneParamFrameSynthesisDot v pick (oneParamLinearFrameCoordDot b v pick x) = x := by
  apply b.repr.injective
  apply Finsupp.ext
  intro i
  rw [oneParamLinear_frame_synthesis_coordinate_dot]
  exact congrFun (oneParamLinear_frame_coord_reconstruct_dot b v pick hn x) i

theorem oneParamLinear_frame_synthesis_injective_dot {I L : Type*}
    [AddCommGroup L] [Module ℝ L] {n : ℕ}
    (b : Basis (Fin n) ℝ L) (v : I → L) (pick : Fin n → I)
    (hn : (oneParamLinearFrameMatrixDot b v pick).det ≠ 0) :
    Function.Injective (oneParamFrameSynthesisDot v pick) := by
  intro z w hzw
  let F := oneParamLinearFrameMatrixDot b v pick
  have he : F *ᵥ z = F *ᵥ w := by
    funext i
    change (oneParamLinearFrameMatrixDot b v pick *ᵥ z) i =
      (oneParamLinearFrameMatrixDot b v pick *ᵥ w) i
    rw [←oneParamLinear_frame_synthesis_coordinate_dot b v pick z i,
      ←oneParamLinear_frame_synthesis_coordinate_dot b v pick w i,hzw]
  have h' := congrArg (fun x : Fin n→ℝ => F⁻¹ *ᵥ x) he
  simpa only [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul F (isUnit_iff_ne_zero.mpr hn),
    Matrix.one_mulVec] using h'

/-- The *actual* span of the current finite family of vectors. -/
def oneParamFiniteGeneratedSpanDot {I V : Type*} [AddCommGroup V] [Module ℝ V] (v : I → V) :
    Submodule ℝ V := Submodule.span ℝ (Set.range v)

def oneParamFiniteGeneratedVectorDot {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (v : I → V) (i : I) : oneParamFiniteGeneratedSpanDot v :=
  ⟨v i,Submodule.subset_span ⟨i,rfl⟩⟩

theorem oneParamFiniteGeneratedVector_span_top_dot {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (v : I → V) :
    Submodule.span ℝ (Set.range (oneParamFiniteGeneratedVectorDot v)) = ⊤ := by
  let L := oneParamFiniteGeneratedSpanDot v
  let w := oneParamFiniteGeneratedVectorDot v
  have hSet : L.subtype '' Set.range w = Set.range v := by
    ext x
    constructor
    · rintro ⟨y,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨w i,⟨i,rfl⟩,rfl⟩
  have hMap : (Submodule.span ℝ (Set.range w)).map L.subtype = L := by
    change (Submodule.span ℝ (Set.range w)).map L.subtype = Submodule.span ℝ (Set.range v)
    rw [Submodule.map_span,hSet]
  apply le_antisymm le_top
  intro x _
  have hx : (x:V) ∈ (Submodule.span ℝ (Set.range w)).map L.subtype := by
    rw [hMap]
    exact x.2
  obtain ⟨y,hy,he⟩ := Submodule.mem_map.mp hx
  have hxy : y = x := Subtype.ext he
  exact hxy ▸ hy

/-- The literal numerical rank of the current generated span. -/
def oneParamFiniteSpanRankDot {I V : Type*} [AddCommGroup V] [Module ℝ V] (v : I → V) : ℕ :=
  Module.finrank ℝ (oneParamFiniteGeneratedSpanDot v)

/-- An actual maximal-volume frame in the literal generated span.
All original scaled columns have coordinates of sup norm at most
one, and reconstruction is injective. No lower determinant bound,
rank continuity or uniform inverse norm is asserted. -/
structure OneParamFiniteSpanFrameDot {I V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (v : I → V) where
  pick : Fin (oneParamFiniteSpanRankDot v) → I
  maximal : oneParamLinearIsMaxFrameDot (Module.finBasis ℝ (oneParamFiniteGeneratedSpanDot v))
    (oneParamFiniteGeneratedVectorDot v) pick
  nonzero : (oneParamLinearFrameMatrixDot (Module.finBasis ℝ (oneParamFiniteGeneratedSpanDot v))
    (oneParamFiniteGeneratedVectorDot v) pick).det ≠ 0
  coord : I → Fin (oneParamFiniteSpanRankDot v)→ℝ
  coord_actual : ∀ i, coord i =
    oneParamLinearFrameCoordDot (Module.finBasis ℝ (oneParamFiniteGeneratedSpanDot v))
      (oneParamFiniteGeneratedVectorDot v) pick (oneParamFiniteGeneratedVectorDot v i)
  coord_bound : ∀ i, ‖coord i‖ ≤ 1
  reconstruct : ∀ i, oneParamFrameSynthesisDot v pick (coord i) = v i
  synthesis_injective : Function.Injective (oneParamFrameSynthesisDot v pick)

/-- At each fixed vector family, take the basis of its actual generated
subtype and the native Cramer maximum-volume selection. This covers
zero-rank and empty families as well as nonzero ranks. -/
theorem oneParamFiniteSpanFrame_exists_dot {I V : Type*} [Fintype I]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (v : I → V) :
    Nonempty (OneParamFiniteSpanFrameDot v) := by
  classical
  let L := oneParamFiniteGeneratedSpanDot v
  let w := oneParamFiniteGeneratedVectorDot v
  let b := Module.finBasis ℝ L
  obtain ⟨pick,hm,hn⟩ := oneParamLinear_exists_max_frame_dot b w
    (oneParamFiniteGeneratedVector_span_top_dot v)
  let c (i : I) := oneParamLinearFrameCoordDot b w pick (w i)
  have hc (i : I) : ‖c i‖≤1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    simpa only [Real.norm_eq_abs,c] using oneParamLinear_frame_word_coord_abs_dot b w pick hm hn i j
  have hrec (i : I) : oneParamFrameSynthesisDot v pick (c i) = v i := by
    have h := congrArg (fun x : L => L.subtype x)
      (oneParamLinear_frame_synthesis_reconstruct_dot b w pick hn (w i))
    change L.subtype (∑ j, c i j • w (pick j)) = L.subtype (w i) at h
    simpa only [map_sum,map_smul,Submodule.subtype_apply] using! h
  have hinj : Function.Injective (oneParamFrameSynthesisDot v pick) := by
    intro z z' he
    apply oneParamLinear_frame_synthesis_injective_dot b w pick hn
    apply L.subtype_injective
    change L.subtype (∑ j,z j • w (pick j)) = L.subtype (∑ j,z' j • w (pick j))
    change (∑ j,z j • v (pick j)) = ∑ j,z' j • v (pick j) at he
    simpa only [map_sum,map_smul,Submodule.subtype_apply] using! he
  exact ⟨⟨pick,hm,hn,c,fun _ => rfl,hc,hrec,hinj⟩⟩

/-- The actual finite scaled word columns of the already selected
intrinsic body/bracket chart at this pointwise parameter and scale. -/
def oneParamWordBodyChartScaledColumnDot {m : ℕ} {f : ℝ→ℝ→Fin m→ℝ} {p : ℝ}
    {B : (Fin m→ℝ)→L[ℝ](Fin m→ℝ)→L[ℝ](Fin m→ℝ)}
    (A : OneParamWordBodyChartDot f p B) (δ x : ℝ) (k : A.table.indices) : Fin m→ℝ :=
  δ^(oneParamBracketWordDegreeDot k.1) • oneParamLineBracketWordDot f B k.1 x

/-- Apply the pointwise generated-span selection to the very same
actual selected scaled words of the combined compact charts. -/
theorem oneParamWordBodyChart_pointwise_frame_dot {m : ℕ} {f : ℝ→ℝ→Fin m→ℝ} {p : ℝ}
    {B : (Fin m→ℝ)→L[ℝ](Fin m→ℝ)→L[ℝ](Fin m→ℝ)}
    (A : OneParamWordBodyChartDot f p B) (δ x : ℝ) :
    Nonempty (OneParamFiniteSpanFrameDot (oneParamWordBodyChartScaledColumnDot A δ x)) :=
  oneParamFiniteSpanFrame_exists_dot (oneParamWordBodyChartScaledColumnDot A δ x)

#check oneParamFrameSynthesisDot
#print axioms oneParamFrameSynthesisDot
#check oneParamLinear_frame_synthesis_coordinate_dot
#print axioms oneParamLinear_frame_synthesis_coordinate_dot
#check oneParamLinear_frame_synthesis_reconstruct_dot
#print axioms oneParamLinear_frame_synthesis_reconstruct_dot
#check oneParamLinear_frame_synthesis_injective_dot
#print axioms oneParamLinear_frame_synthesis_injective_dot
#check oneParamFiniteGeneratedSpanDot
#print axioms oneParamFiniteGeneratedSpanDot
#check oneParamFiniteGeneratedVectorDot
#print axioms oneParamFiniteGeneratedVectorDot
#check oneParamFiniteGeneratedVector_span_top_dot
#print axioms oneParamFiniteGeneratedVector_span_top_dot
#check oneParamFiniteSpanRankDot
#print axioms oneParamFiniteSpanRankDot
#check OneParamFiniteSpanFrameDot
#print axioms OneParamFiniteSpanFrameDot
#check oneParamFiniteSpanFrame_exists_dot
#print axioms oneParamFiniteSpanFrame_exists_dot
#check oneParamWordBodyChartScaledColumnDot
#print axioms oneParamWordBodyChartScaledColumnDot
#check oneParamWordBodyChart_pointwise_frame_dot
#print axioms oneParamWordBodyChart_pointwise_frame_dot

end Wigner.Supplement51.Parametric
