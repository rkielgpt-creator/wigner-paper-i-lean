module
public import WignerSupplementActualWordCoefficientCompactDot

@[expose] public section

/-! Final exact analytic compactification interface for the
literal actual finite word Gram. Actual positive sampled rank
is supplied by the separate sampled-loop proof; it passes to
the closure of actual coefficient arrays by joint continuity.
This supplies the exact analytic compact family, including
relative-to-subtype full local directional continuity, to the
uniform finite-type/sublevel receiver. No compact-limit group
or rank extrapolation from bounded structure constants. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Set Matrix
open scoped Topology BigOperators

variable {I J V : Type*} [Fintype I] [Fintype J] [NormedAddCommGroup V] [NormedSpace ℝ V]

def paperCoefficientWordGramDetDot {m : ℕ}
    (c : I→ℝ) (L : I→V→L[ℝ] ℝ) (s : List I) (v : J→(I→ℝ))
    (θ : PaperWordCoefficientArrayDot I (Fin m→ℝ)) (x : V) : ℝ :=
  let W : Matrix (Fin m) J ℝ := fun i j=>paperCoefficientWordColumnDot
    (fun i (a : PaperWordCoefficientArrayDot I (Fin m→ℝ))=>a.1 i)
    (fun i (a : PaperWordCoefficientArrayDot I (Fin m→ℝ))=>a.2 i) c L s (v j) θ x i
  Matrix.det (W*Wᵀ)

omit [Fintype I] in
theorem paperCoefficientWordGramDet_analytic_box_dot {m : ℕ}
    (c : I→ℝ) (L : I→V→L[ℝ] ℝ) (s : List I) (v : J→(I→ℝ)) (U : Set V)
    (CA KA Cw Kw : ℝ) (hCA : 0≤CA) (hKA : 1≤KA) (hCw : 0≤Cw) (hKw : 1≤Kw)
    (hRA : ∀ i∈s,∀ x∈U,|c i+L i x|<1/(2*KA))
    (hRW : ∀ i∈s,∀ x∈U,|c i+L i x|<1/(2*Kw)) :
    PaperJointDirectionalAnalyticDot (paperCoefficientWordGramDetDot (m:=m) c L s v)
      (paperWordCoefficientBoxDot I (Fin m→ℝ) CA KA Cw Kw) U := by
  apply paperCoefficientWordGram_jointDirectionalAnalytic_dot
    (fun i (a : PaperWordCoefficientArrayDot I (Fin m→ℝ))=>a.1 i) (fun i a=>a.2 i)
    c L s v _ U CA KA Cw Kw hCA hKA hCw hKw
  · intro i _
    exact ((continuous_apply i).comp continuous_fst).continuousOn
  · intro i _
    exact ((continuous_apply i).comp continuous_snd).continuousOn
  · intro i _ a ha
    exact ha.1 i
  · intro i _ a ha
    exact ha.2 i
  · exact hRA
  · exact hRW

/-- Uniform positive value at the common sampled point
passes from the exact actual array family to its compact
closure. This is solely continuity of the actual polynomial
of the true coefficient sums, not a new rank argument. -/
theorem paperCoefficientGram_closure_positive_dot {Θ : Type*} [TopologicalSpace Θ] [T2Space Θ]
    (f : Θ→V→ℝ) (B : Set Θ) (U : Set V) (A : Set Θ)
    (hB : IsCompact B) (hA : A⊆B) (h : PaperJointDirectionalAnalyticDot f B U)
    (x₀ : V) (hx₀ : x₀∈U) (c : ℝ)
    (hRank : ∀ θ∈A,c≤f θ x₀) :
    IsCompact (closure A) ∧ PaperJointDirectionalAnalyticDot f (closure A) U ∧
      ∀ θ∈closure A,c≤f θ x₀ := by
  have hK : closure A⊆B := closure_minimal hA hB.isClosed
  have hCompact : IsCompact (closure A) := hB.of_isClosed_subset isClosed_closure hK
  have hEval : ContinuousOn (fun θ=>f θ x₀) B := by
    let F := fun θ : Θ=>(θ,x₀)
    have hFc : Continuous F := continuous_id.prodMk continuous_const
    have hMap : MapsTo F B (B×ˢ U) := fun θ hθ=>⟨hθ,hx₀⟩
    have h₀ := (h.jets 0 (0:V)).comp hFc.continuousOn hMap
    simpa only [paperDirectionalJetDot,iteratedDeriv_zero,zero_smul,add_zero,Function.comp_def,F] using h₀
  let K := B∩(fun θ=>f θ x₀)⁻¹' Ici c
  have hKclosed : IsClosed K := hEval.preimage_isClosed_of_isClosed hB.isClosed isClosed_Ici
  have hAK : A⊆K := fun θ hθ=>⟨hA hθ,hRank θ hθ⟩
  exact ⟨hCompact,paperJointDirectionalAnalytic_monoParameter_dot h hK,
    fun θ hθ=>(closure_minimal hAK hKclosed hθ).2⟩

#print axioms paperCoefficientWordGramDet_analytic_box_dot
#print axioms paperCoefficientGram_closure_positive_dot
end Wigner.SupplementPV.AnalyticWordControlDot

namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot Matrix Set
open scoped Matrix.Norms.Operator Topology ContDiff BigOperators
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

variable {d m : ℕ} {I J V : Type*} [Fintype I] [Fintype J] [NormedAddCommGroup V] [NormedSpace ℝ V]

def paperActualWordGramDetDot (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin m) ℝ G) (q : Mat d→ₗ[ℝ] G)
    (Z : I→ℝ→Mat d) (c : I→ℝ) (L : I→V→L[ℝ] ℝ) (s : List I) (v : J→(I→ℝ)) (x : V) : ℝ :=
  let W : Matrix (Fin m) J ℝ := fun i j=>paperActualMatrixWordRightColumnsDot G b q s Z
    (fun k=>c k+L k x) (v j) i
  Matrix.det (W*Wᵀ)

theorem paperActualWordGramDet_coefficient_eq_dot
    (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin m) ℝ G) (q : Mat d→ₗ[ℝ] G)
    (Z : I→ℝ→Mat d) (c : I→ℝ) (L : I→V→L[ℝ] ℝ) (s : List I) (v : J→(I→ℝ)) (x : V)
    (hA : ∀ i∈s,HasSum (fun n=>(c i+L i x)^n • (paperActualWordCoefficientArrayDot G b q Z).1 i n)
      (paperActualBasisRightAdjointDot G b q (Z i (c i+L i x))))
    (hw : ∀ i∈s,HasSum (fun n=>(c i+L i x)^n • (paperActualWordCoefficientArrayDot G b q Z).2 i n)
      (paperBasisAmbientCoordinateDot G b q (paperMatrixRightBodyDot (Z i) (c i+L i x)))) :
    paperCoefficientWordGramDetDot c L s v (paperActualWordCoefficientArrayDot G b q Z) x =
      paperActualWordGramDetDot G b q Z c L s v x := by
  unfold paperCoefficientWordGramDetDot paperActualWordGramDetDot
  have he : (fun i j=>paperCoefficientWordColumnDot
      (fun i (a : PaperWordCoefficientArrayDot I (Fin m→ℝ))=>a.1 i)
      (fun i a=>a.2 i) c L s (v j) (paperActualWordCoefficientArrayDot G b q Z) x i : Matrix (Fin m) J ℝ) =
    (fun i j=>paperActualMatrixWordRightColumnsDot G b q s Z (fun k=>c k+L k x) (v j) i) := by
    ext i j
    exact congrArg (fun w : Fin m→ℝ=>w i)
      (paperActualWordCoefficientColumn_eq_dot G b q Z c L s (v j) x hA hw)
  rw [he]

/-- Exact actual compact analytic Gram family. The actual
rank input is at x₀ for all actual frames, with one strictly
positive uniform lower bound. The resulting compact parameter
family is the closure of those same actual coefficient
arrays, and the determinant agrees with the literal physical
word columns wherever the actual atom series represent them. -/
theorem paperActualWordGram_compactAnalyticFamily_dot {P : Type*}
    (G : LieSubalgebra ℝ (Mat d)) (b : P→Module.Basis (Fin m) ℝ G) (q : Mat d→ₗ[ℝ] G)
    (Z : P→I→ℝ→Mat d) (c : I→ℝ) (L : I→V→L[ℝ] ℝ) (s : List I) (v : J→(I→ℝ)) (U : Set V)
    (CA KA Cw Kw : ℝ) (hCA : 0≤CA) (hKA : 1≤KA) (hCw : 0≤Cw) (hKw : 1≤Kw)
    (hRangeA : ∀ i∈s,∀ x∈U,|c i+L i x|<1/(2*KA))
    (hRangew : ∀ i∈s,∀ x∈U,|c i+L i x|<1/(2*Kw))
    (hBox : ∀ p,paperActualWordCoefficientArrayDot G (b p) q (Z p)∈
      paperWordCoefficientBoxDot I (Fin m→ℝ) CA KA Cw Kw)
    (hActual : ∀ p i, i∈s → ∀ x∈U,
      HasSum (fun n=>(c i+L i x)^n • (paperActualWordCoefficientArrayDot G (b p) q (Z p)).1 i n)
        (paperActualBasisRightAdjointDot G (b p) q (Z p i (c i+L i x))) ∧
      HasSum (fun n=>(c i+L i x)^n • (paperActualWordCoefficientArrayDot G (b p) q (Z p)).2 i n)
        (paperBasisAmbientCoordinateDot G (b p) q (paperMatrixRightBodyDot (Z p i) (c i+L i x))))
    (x₀ : V) (hx₀ : x₀∈U) (η : ℝ) (_hη : 0<η)
    (hRank : ∀ p,η≤paperActualWordGramDetDot G (b p) q (Z p) c L s v x₀) :
    let a := fun p : P=>paperActualWordCoefficientArrayDot G (b p) q (Z p)
    let K := closure (Set.range a)
    let D := paperCoefficientWordGramDetDot (m:=m) c L s v
    IsCompact K ∧ PaperJointDirectionalAnalyticDot D K U ∧
      (∀ p x,x∈U → D (a p) x=paperActualWordGramDetDot G (b p) q (Z p) c L s v x) ∧
      (∀ θ∈K,η≤D θ x₀) := by
  dsimp only
  let a := fun p : P=>paperActualWordCoefficientArrayDot G (b p) q (Z p)
  let Box := paperWordCoefficientBoxDot I (Fin m→ℝ) CA KA Cw Kw
  let D := paperCoefficientWordGramDetDot (m:=m) c L s v
  have hD := paperCoefficientWordGramDet_analytic_box_dot (m:=m) c L s v U
    CA KA Cw Kw hCA hKA hCw hKw hRangeA hRangew
  have hEq (p : P) (x : V) (hx : x∈U) : D (a p) x=paperActualWordGramDetDot G (b p) q (Z p) c L s v x :=
    paperActualWordGramDet_coefficient_eq_dot G (b p) q (Z p) c L s v x
      (fun i hi=>(hActual p i hi x hx).1) (fun i hi=>(hActual p i hi x hx).2)
  have hB : IsCompact Box := paperWordCoefficientBox_isCompact_dot CA KA Cw Kw
  have ha : Set.range a⊆Box := by
    rintro θ ⟨p,rfl⟩
    exact hBox p
  have hRank' (θ : PaperWordCoefficientArrayDot I (Fin m→ℝ)) (hθ : θ∈Set.range a) : η≤D θ x₀ := by
    obtain ⟨p,rfl⟩ := hθ
    rw [hEq p x₀ hx₀]
    exact hRank p
  obtain ⟨hK,hDK,hr⟩ := paperCoefficientGram_closure_positive_dot D Box U (Set.range a) hB ha hD x₀ hx₀ η hRank'
  exact ⟨hK,hDK,hEq,hr⟩

#print axioms paperActualWordGramDet_coefficient_eq_dot
#print axioms paperActualWordGram_compactAnalyticFamily_dot
end Flandrin.Graph
