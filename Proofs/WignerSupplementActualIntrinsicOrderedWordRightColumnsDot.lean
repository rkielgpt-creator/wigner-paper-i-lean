module
public import WignerSupplementActualIntrinsicSignedContractedFieldsDot
public import WignerSupplementActualWordRightLogColumnsDot

@[expose] public section

/-! Actual full finite ordered intrinsic group-word right
logarithmic derivative. The literal list may contain repeated
scalar indices (in particular the two Y halves of the
symmetric atom). The generic normalized right-column recursion
sums all occurrences; no one-coordinate occurrence is removed.
The ambient derivative is the true chart derivative of the
right increment through identity, and its normalized value
uses the same actual preserved generated subspace. -/
noncomputable section
namespace Wigner.Supplement51.Parametric
open Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot
open Set Filter
open scoped Topology BigOperators

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

/-- Actual right increment of a product is the ordered product
of the first increment and the current first conjugate of the
second. The genuine local derivative and chain rule give the
right-body sum, without a chart multiplication assertion away
from identity. -/
theorem intrinsicActualProductRightIncrement_hasDerivAt_dot
    (a b : ℝ→G) (u v : E) (ha : ContinuousAt a 0) (hb : ContinuousAt b 0)
    (hConj : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (a 0)) 0)
    (hA : HasDerivAt (fun t : ℝ=>C.chart (a t*(a 0)⁻¹)) u 0)
    (hB : HasDerivAt (fun t : ℝ=>C.chart (b t*(b 0)⁻¹)) v 0) :
    HasDerivAt (fun t : ℝ=>C.chart ((a t*b t)*(a 0*b 0)⁻¹))
      (u+oneParamActualGroupAdDot C (a 0) v) 0 := by
  let A := fun t : ℝ=>a t*(a 0)⁻¹
  let B := fun t : ℝ=>b t*(b 0)⁻¹
  let D := fun t : ℝ=>(a 0*B t)*(a 0)⁻¹
  have hA₀ : A 0=1 := by simp [A]
  have hB₀ : B 0=1 := by simp [B]
  have hD₀ : D 0=1 := by simp [D,hB₀]
  have hAc : ContinuousAt A 0 := ha.mul continuousAt_const
  have hBc : ContinuousAt B 0 := hb.mul continuousAt_const
  have hDc : ContinuousAt D 0 := (continuousAt_const.mul hBc).mul continuousAt_const
  have hd := oneParamActualConjugatedIncrement_hasDerivAt_dot C (a 0) B v hConj hB₀ hBc hB
  have hprod := oneParamActualProductIncrement_hasDerivAt_dot C A D _ _ hA₀ hD₀ hAc hDc hA hd
  have he : (fun t : ℝ=>C.chart (A t*D t))=
      (fun t : ℝ=>C.chart ((a t*b t)*(a 0*b 0)⁻¹)) := by
    funext t
    congr 1
    dsimp only [A,B,D]
    group
  rw [he] at hprod
  exact hprod

def intrinsicActualOrderedWordDot {I : Type*} (Z : I→ℝ→G) (L : List I) (x : I→ℝ) : G :=
  (L.map (fun i=>Z i (x i))).prod

@[simp] theorem intrinsicActualOrderedWord_nil_dot {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {I : Type*} (Z : I→ℝ→G) (x : I→ℝ) :
    intrinsicActualOrderedWordDot Z [] x=1 := rfl

@[simp] theorem intrinsicActualOrderedWord_cons_dot {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {I : Type*} (Z : I→ℝ→G)
    (i : I) (L : List I) (x : I→ℝ) :
    intrinsicActualOrderedWordDot Z (i::L) x=Z i (x i)*intrinsicActualOrderedWordDot Z L x := rfl

theorem intrinsicActualOrderedWord_append_dot {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {I : Type*} (Z : I→ℝ→G)
    (L K : List I) (x : I→ℝ) :
    intrinsicActualOrderedWordDot Z (L++K) x=
      intrinsicActualOrderedWordDot Z L x*intrinsicActualOrderedWordDot Z K x := by
  simp only [intrinsicActualOrderedWordDot,List.map_append,List.prod_append]

theorem intrinsicActualOrderedWord_flatten_dot {I : Type*} (Z : I→ℝ→G)
    (L : List (List I)) (x : I→ℝ) :
    intrinsicActualOrderedWordDot Z L.flatten x=
      (L.map (fun K=>intrinsicActualOrderedWordDot Z K x)).prod := by
  induction L with
  | nil => rfl
  | cons K L ih =>
    simp only [List.flatten_cons,intrinsicActualOrderedWord_append_dot,List.map_cons,List.prod_cons,ih]

theorem intrinsicActualOrderedWord_congr_dot {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {I : Type*} (Z Z' : I→ℝ→G)
    (L : List I) (x x' : I→ℝ) (h : ∀ i∈L,Z i (x i)=Z' i (x' i)) :
    intrinsicActualOrderedWordDot Z L x=intrinsicActualOrderedWordDot Z' L x' := by
  unfold intrinsicActualOrderedWordDot
  apply congrArg List.prod
  exact List.map_congr_left h

theorem intrinsicActualOrderedWord_line_continuous_dot {I : Type*} (Z : I→ℝ→G)
    (L : List I) (x v : I→ℝ) (hZ : ∀ i∈L,Continuous (Z i)) :
    Continuous (fun t : ℝ=>intrinsicActualOrderedWordDot Z L (x+t•v)) := by
  induction L with
  | nil => exact continuous_const
  | cons i L ih =>
    have hc : Continuous (fun t : ℝ=>(x+t•v) i) := by
      simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] using!
        (continuous_const.add (continuous_id.mul continuous_const) :
          Continuous (fun t : ℝ=>x i+t*v i))
    exact ((hZ i (by simp)).comp hc).mul (ih (fun j hj=>hZ j (List.mem_cons_of_mem _ hj)))

/-- Literal all-direction right increment derivative. The
actual repeated-index word is not replaced by a distinct list.
Every letter contributes via the existing generic right column
recursion using its actual ambient right body and actual
current conjugation. -/
theorem intrinsicActualOrderedWord_rightIncrement_hasDerivAt_dot {I : Type*} [Fintype I]
    (Z : I→ℝ→G) (L : List I) (x v : I→ℝ) (w : I→E)
    (hZ : ∀ i∈L,Continuous (Z i))
    (hD : ∀ i∈L,HasDerivAt (fun t : ℝ=>C.chart (Z i (x i+t)*(Z i (x i))⁻¹)) (w i) 0)
    (hConj : ∀ i∈L,DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (Z i (x i))) 0) :
    HasDerivAt (fun t : ℝ=>C.chart (intrinsicActualOrderedWordDot Z L (x+t•v)*
        (intrinsicActualOrderedWordDot Z L x)⁻¹))
      (paperNormalizedRightWordColumnsDot
        (fun i=>oneParamActualGroupAdDot C (Z i (x i))) w L v) 0 := by
  induction L with
  | nil =>
    simpa [intrinsicActualOrderedWordDot,paperNormalizedRightWordColumnsDot] using
      (hasDerivAt_const (0:ℝ) (C.chart (1:G)))
  | cons i L ih =>
    let a := fun t : ℝ=>Z i ((x+t•v) i)
    let b := fun t : ℝ=>intrinsicActualOrderedWordDot Z L (x+t•v)
    have ha₀ : a 0=Z i (x i) := by simp [a]
    have hb₀ : b 0=intrinsicActualOrderedWordDot Z L x := by simp [b]
    have ha : ContinuousAt a 0 := by
      have hc : Continuous (fun t : ℝ=>(x+t•v) i) := by
        simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] using!
          (continuous_const.add (continuous_id.mul continuous_const) :
            Continuous (fun t : ℝ=>x i+t*v i))
      exact ((hZ i (by simp)).comp hc).continuousAt
    have hb : ContinuousAt b 0 :=
      (intrinsicActualOrderedWord_line_continuous_dot Z L x v
        (fun j hj=>hZ j (List.mem_cons_of_mem _ hj))).continuousAt
    have hs : HasDerivAt (fun t : ℝ=>t*v i) (v i) 0 := by
      simpa only [id,one_mul] using (hasDerivAt_id (0:ℝ)).mul_const (v i)
    have hi := (hD i (by simp)).scomp_of_eq 0 hs (by simp)
    have hAi : HasDerivAt (fun t : ℝ=>C.chart (a t*(a 0)⁻¹)) (v i • w i) 0 := by
      simpa only [a,ha₀,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul,zero_mul,add_zero] using hi
    have hBt := ih (fun j hj=>hZ j (List.mem_cons_of_mem _ hj))
      (fun j hj=>hD j (List.mem_cons_of_mem _ hj))
      (fun j hj=>hConj j (List.mem_cons_of_mem _ hj))
    have hB : HasDerivAt (fun t : ℝ=>C.chart (b t*(b 0)⁻¹))
        (paperNormalizedRightWordColumnsDot
          (fun j=>oneParamActualGroupAdDot C (Z j (x j))) w L v) 0 := by
      simpa only [b,hb₀,zero_smul,add_zero] using hBt
    have h := intrinsicActualProductRightIncrement_hasDerivAt_dot C a b _ _ ha hb
      (by rw [ha₀]; exact hConj i (by simp)) hAi hB
    simpa only [a,b,ha₀,hb₀,intrinsicActualOrderedWord_cons_dot,
      paperNormalizedRightWordColumns_cons_dot] using h

/-- The ambient right column recursion remains in the actual
preserved subspace, and its true finite-basis coordinate is
exactly the normalized recursion. The induction uses the
embedding inverse solely on actual tail vectors in P. -/
theorem intrinsicActualWordColumns_coordinate_dot {I : Type*} [Fintype I] {m : ℕ}
    (P : Submodule ℝ E) (B : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P)
    (hq : ∀ z : P,q (z:E)=z) (A : I→E→L[ℝ]E) (w : I→E) (L : List I) (v : I→ℝ)
    (hw : ∀ i∈L,w i∈P) (hA : ∀ i∈L,∀ z : E,z∈P→A i z∈P) :
    let z := paperNormalizedRightWordColumnsDot A w L v
    let W := paperNormalizedRightWordColumnsDot
      (fun i=>intrinsicBasisAdjointTransportCLMDot P B q (A i))
      (fun i=>intrinsicBasisAmbientCoordinateDot B q (w i)) L v
    z∈P ∧ intrinsicBasisAmbientCoordinateDot B q z=W := by
  induction L with
  | nil =>
    change (0:E)∈P ∧ intrinsicBasisAmbientCoordinateDot B q 0=0
    exact ⟨P.zero_mem,map_zero _⟩
  | cons i L ih =>
    have hTail := ih (fun j hj=>hw j (List.mem_cons_of_mem _ hj))
      (fun j hj=>hA j (List.mem_cons_of_mem _ hj))
    let z := paperNormalizedRightWordColumnsDot A w L v
    let W := paperNormalizedRightWordColumnsDot
      (fun j=>intrinsicBasisAdjointTransportCLMDot P B q (A j))
      (fun j=>intrinsicBasisAmbientCoordinateDot B q (w j)) L v
    have hz : z∈P := hTail.1
    have hW : intrinsicBasisAmbientCoordinateDot B q z=W := hTail.2
    simp only [paperNormalizedRightWordColumns_cons_dot]
    refine ⟨P.add_mem (P.smul_mem (v i) (hw i (by simp))) (hA i (by simp) z hz),?_⟩
    change intrinsicBasisAmbientCoordinateDot B q (v i • w i+A i z)=
      v i • intrinsicBasisAmbientCoordinateDot B q (w i)+
        intrinsicBasisAdjointTransportCLMDot P B q (A i) W
    rw [map_add,map_smul,intrinsicBasisAdjointTransport_apply_dot,←hW,
      intrinsicBasisEmbedding_coordinate_of_mem_dot P B q hq z hz]

/-- Actual normalized full word right derivative reconstructed
in the ambient tangent chart from the genuine generated basis.
This is the exact literal scope subsequently used by both the
sample-rank and moving insertion receivers. -/
theorem intrinsicActualOrderedWord_normalized_rightIncrement_dot {I : Type*} [Fintype I] {m : ℕ}
    (P : Submodule ℝ E) (B : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P)
    (hq : ∀ z : P,q (z:E)=z) (Z : I→ℝ→G) (L : List I) (x v : I→ℝ) (w : I→E)
    (hZ : ∀ i∈L,Continuous (Z i))
    (hD : ∀ i∈L,HasDerivAt (fun t : ℝ=>C.chart (Z i (x i+t)*(Z i (x i))⁻¹)) (w i) 0)
    (hConj : ∀ i∈L,DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (Z i (x i))) 0)
    (hw : ∀ i∈L,w i∈P)
    (hA : ∀ i∈L,∀ z : E,z∈P → oneParamActualGroupAdDot C (Z i (x i)) z∈P) :
    let W := paperNormalizedRightWordColumnsDot
      (fun i=>intrinsicBasisAdjointTransportCLMDot P B q (oneParamActualGroupAdDot C (Z i (x i))))
      (fun i=>intrinsicBasisAmbientCoordinateDot B q (w i)) L v
    HasDerivAt (fun t : ℝ=>C.chart (intrinsicActualOrderedWordDot Z L (x+t•v)*
        (intrinsicActualOrderedWordDot Z L x)⁻¹))
      (intrinsicBasisAmbientEmbeddingDot P B W) 0 := by
  let A := fun i=>oneParamActualGroupAdDot C (Z i (x i))
  let z := paperNormalizedRightWordColumnsDot A w L v
  let W := paperNormalizedRightWordColumnsDot
    (fun i=>intrinsicBasisAdjointTransportCLMDot P B q (A i))
    (fun i=>intrinsicBasisAmbientCoordinateDot B q (w i)) L v
  have h := intrinsicActualOrderedWord_rightIncrement_hasDerivAt_dot C Z L x v w hZ hD hConj
  have hCoord := intrinsicActualWordColumns_coordinate_dot P B q hq A w L v hw hA
  have he : intrinsicBasisAmbientEmbeddingDot P B W=z := by
    rw [←(show intrinsicBasisAmbientCoordinateDot B q z=W from hCoord.2),
      intrinsicBasisEmbedding_coordinate_of_mem_dot P B q hq z hCoord.1]
  change HasDerivAt (fun t : ℝ=>C.chart (intrinsicActualOrderedWordDot Z L (x+t•v)*
      (intrinsicActualOrderedWordDot Z L x)⁻¹)) (intrinsicBasisAmbientEmbeddingDot P B W) 0
  rw [he]
  exact h

#print axioms intrinsicActualProductRightIncrement_hasDerivAt_dot
#print axioms intrinsicActualOrderedWord_nil_dot
#print axioms intrinsicActualOrderedWord_cons_dot
#print axioms intrinsicActualOrderedWord_append_dot
#print axioms intrinsicActualOrderedWord_flatten_dot
#print axioms intrinsicActualOrderedWord_congr_dot
#print axioms intrinsicActualOrderedWord_line_continuous_dot
#print axioms intrinsicActualOrderedWord_rightIncrement_hasDerivAt_dot
#print axioms intrinsicActualWordColumns_coordinate_dot
#print axioms intrinsicActualOrderedWord_normalized_rightIncrement_dot
end Wigner.Supplement51.Parametric
