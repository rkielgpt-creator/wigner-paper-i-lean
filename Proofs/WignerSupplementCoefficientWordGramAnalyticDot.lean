module
public import WignerSupplementJointDirectionalAnalyticJetGrammarDot
public import WignerSupplementActualWordRightLogColumnsDot
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-! Exact analytic word-column recursion and Gram polynomial
on compact coefficient arrays. Every letter's actual right
adjoint and right-log coefficient array remains independent
in product topology. Fixed affine parameter maps encode
actual frozen letters and active sample parameters. The
normalized word columns are the same actual recursion as36.
No rank assumption is used for their analytic properties. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Set Matrix
open scoped Topology BigOperators ContDiff

variable {Θ V I E : Type*} [TopologicalSpace Θ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Coefficient-generated copy of the *literal* normalized
right word columns. v is a fixed parameter direction in
the full letter-coordinate space. -/
def paperCoefficientWordColumnDot
    (A : I→Θ→ℕ→(E→L[ℝ] E)) (w : I→Θ→ℕ→E)
    (c : I→ℝ) (L : I→V→L[ℝ] ℝ) (s : List I) (v : I→ℝ) (θ : Θ) (x : V) : E :=
  paperNormalizedRightWordColumnsDot
    (fun i=>(paperScalarCoefficientFormalSeriesDot (A i θ)).sum (c i+L i x))
    (fun i=>(paperScalarCoefficientFormalSeriesDot (w i θ)).sum (c i+L i x))
    s v

/-- True analyticity and joint actual directional derivative
continuity of every fixed column of every literal finite
word. The affine maps may freeze letters or rescale active
ones. All coefficients in the actual closure retain only
their geometric bounds; no limit group is constructed. -/
theorem paperCoefficientWordColumn_jointDirectionalAnalytic_dot
    (A : I→Θ→ℕ→(E→L[ℝ] E)) (w : I→Θ→ℕ→E)
    (c : I→ℝ) (L : I→V→L[ℝ] ℝ) (s : List I) (v : I→ℝ) (K : Set Θ) (U : Set V)
    (CA KA Cw Kw : ℝ) (hCA : 0≤CA) (hKA : 1≤KA) (hCw : 0≤Cw) (hKw : 1≤Kw)
    (hAc : ∀ i∈s,ContinuousOn (A i) K) (hWc : ∀ i∈s,ContinuousOn (w i) K)
    (hAB : ∀ i∈s,∀ θ∈K,A i θ∈paperGeometricCoefficientBoxDot (E→L[ℝ] E) CA KA)
    (hWB : ∀ i∈s,∀ θ∈K,w i θ∈paperGeometricCoefficientBoxDot E Cw Kw)
    (hRA : ∀ i∈s,∀ x∈U,|c i+L i x|<1/(2*KA))
    (hRW : ∀ i∈s,∀ x∈U,|c i+L i x|<1/(2*Kw)) :
    PaperJointDirectionalAnalyticDot (paperCoefficientWordColumnDot A w c L s v) K U := by
  let : IsBoundedSMul (E→L[ℝ] E) E :=
    IsBoundedSMul.of_norm_smul_le (fun A v=>A.le_opNorm v)
  let : IsScalarTower ℝ (E→L[ℝ] E) E := ⟨fun _ _ _=>rfl⟩
  induction s with
  | nil =>
    exact paperJointDirectionalAnalytic_const_dot K U (0:E)
  | cons i s ih =>
    have hAi := paperJointDirectionalAnalytic_coeffAffine_dot (A i) K U CA KA hCA hKA
      (hAc i (by simp)) (hAB i (by simp)) (c i) (L i) (hRA i (by simp))
    have hWi := paperJointDirectionalAnalytic_coeffAffine_dot (w i) K U Cw Kw hCw hKw
      (hWc i (by simp)) (hWB i (by simp)) (c i) (L i) (hRW i (by simp))
    have hTail := ih
      (fun j hj=>hAc j (List.mem_cons_of_mem _ hj))
      (fun j hj=>hWc j (List.mem_cons_of_mem _ hj))
      (fun j hj=>hAB j (List.mem_cons_of_mem _ hj))
      (fun j hj=>hWB j (List.mem_cons_of_mem _ hj))
      (fun j hj=>hRA j (List.mem_cons_of_mem _ hj))
      (fun j hj=>hRW j (List.mem_cons_of_mem _ hj))
    have hHead := paperJointDirectionalAnalytic_clm_dot (v i • ContinuousLinearMap.id ℝ E) hWi
    have hAction := paperJointDirectionalAnalytic_smul_dot hAi hTail
    exact paperJointDirectionalAnalytic_add_dot hHead hAction

/-- Exact finite rectangular Gram determinant grammar. The
columns can be arbitrary fixed projections of the word
column operator, and no full ambient rank is asserted. -/
theorem paperJointDirectionalAnalytic_gramDet_dot {R J : Type*} [Fintype R] [DecidableEq R] [Fintype J]
    (W : Θ→V→Matrix R J ℝ) (K : Set Θ) (U : Set V)
    (hW : ∀ i j,PaperJointDirectionalAnalyticDot (fun θ x=>W θ x i j) K U) :
    PaperJointDirectionalAnalyticDot (fun θ x=>Matrix.det (W θ x*(W θ x)ᵀ)) K U := by
  classical
  let G := fun θ x=>W θ x*(W θ x)ᵀ
  have hG (i l : R) : PaperJointDirectionalAnalyticDot (fun θ x=>G θ x i l) K U := by
    have hs := paperJointDirectionalAnalytic_finsetSum_dot (Finset.univ : Finset J)
      (fun j θ x=>W θ x i j*W θ x l j) K U
      (fun j _=>paperJointDirectionalAnalytic_mul_dot (hW i j) (hW l j))
    simpa only [G,Matrix.mul_apply,Matrix.transpose_apply] using hs
  have hProd (σ : Equiv.Perm R) : PaperJointDirectionalAnalyticDot
      (fun θ x=>∏ i : R,G θ x (σ i) i) K U :=
    paperJointDirectionalAnalytic_finsetProd_dot Finset.univ _ K U (fun i _=>hG (σ i) i)
  have hSigned (σ : Equiv.Perm R) : PaperJointDirectionalAnalyticDot
      (fun θ x=>Equiv.Perm.sign σ • ∏ i : R,G θ x (σ i) i) K U := by
    have h := paperJointDirectionalAnalytic_clm_dot
      (((↑(Equiv.Perm.sign σ):ℤ):ℝ) • ContinuousLinearMap.id ℝ ℝ) (hProd σ)
    simpa only [smul_apply,ContinuousLinearMap.id_apply,
      Int.cast_smul_eq_zsmul ℝ,Units.smul_def] using h
  have h := paperJointDirectionalAnalytic_finsetSum_dot (Finset.univ : Finset (Equiv.Perm R))
    _ K U (fun σ _=>hSigned σ)
  simpa only [G,Matrix.det_apply] using h

/-- All actual coefficient-generated word Gram entries and
the determinant are analytic, with continuous actual line
derivative jets of every finite order, including when the
true selected frame varies without continuity. -/
theorem paperCoefficientWordGram_jointDirectionalAnalytic_dot {m : ℕ} {J : Type*} [Fintype J]
    (A : I→Θ→ℕ→((Fin m→ℝ)→L[ℝ] (Fin m→ℝ))) (w : I→Θ→ℕ→(Fin m→ℝ))
    (c : I→ℝ) (L : I→V→L[ℝ] ℝ) (s : List I) (v : J→(I→ℝ)) (K : Set Θ) (U : Set V)
    (CA KA Cw Kw : ℝ) (hCA : 0≤CA) (hKA : 1≤KA) (hCw : 0≤Cw) (hKw : 1≤Kw)
    (hAc : ∀ i∈s,ContinuousOn (A i) K) (hWc : ∀ i∈s,ContinuousOn (w i) K)
    (hAB : ∀ i∈s,∀ θ∈K,A i θ∈paperGeometricCoefficientBoxDot ((Fin m→ℝ)→L[ℝ] (Fin m→ℝ)) CA KA)
    (hWB : ∀ i∈s,∀ θ∈K,w i θ∈paperGeometricCoefficientBoxDot (Fin m→ℝ) Cw Kw)
    (hRA : ∀ i∈s,∀ x∈U,|c i+L i x|<1/(2*KA))
    (hRW : ∀ i∈s,∀ x∈U,|c i+L i x|<1/(2*Kw)) :
    let W : Θ→V→Matrix (Fin m) J ℝ := fun θ x i j=>paperCoefficientWordColumnDot A w c L s (v j) θ x i
    PaperJointDirectionalAnalyticDot (fun θ x=>Matrix.det (W θ x*(W θ x)ᵀ)) K U := by
  dsimp only
  apply paperJointDirectionalAnalytic_gramDet_dot
  intro i j
  exact paperJointDirectionalAnalytic_clm_dot (ContinuousLinearMap.proj i)
    (paperCoefficientWordColumn_jointDirectionalAnalytic_dot A w c L s (v j) K U
      CA KA Cw Kw hCA hKA hCw hKw hAc hWc hAB hWB hRA hRW)

#print axioms paperCoefficientWordColumn_jointDirectionalAnalytic_dot
#print axioms paperJointDirectionalAnalytic_gramDet_dot
#print axioms paperCoefficientWordGram_jointDirectionalAnalytic_dot
end Wigner.SupplementPV.AnalyticWordControlDot
