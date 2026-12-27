module
public import WignerSupplementActualSignedAtomsRightFieldsDot

@[expose] public section

/-! Literal actual finite signed word right-log derivative
columns. The recursion is the actual product rule:
for P=U·V, normalized right body is w_U+Ad(U)w_V.
This is valid for arbitrary finite ordered words, with
repeated index occurrences included. A moving left shift
h(s)·word(p) has an exact common ambient reconstruction V,
so the normalized parameter columns W(p) do not depend on s
and its normalized time direction u(s) does not depend on p.
No uniform ambient coordinate inverse or ambient full rank. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open scoped BigOperators

variable {I F : Type*} [Fintype I] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Actual ordered normalized right-log column recursion. -/
def paperNormalizedRightWordColumnsDot (A : I→F→L[ℝ] F) (w : I→F) (s : List I) :
    (I→ℝ)→L[ℝ] F :=
  List.rec 0 (fun i _ tail => (ContinuousLinearMap.proj i).smulRight (w i) + (A i).comp tail) s

omit [Fintype I] in
@[simp] theorem paperNormalizedRightWordColumns_nil_dot (A : I→F→L[ℝ] F) (w : I→F) :
    paperNormalizedRightWordColumnsDot A w []=0 := rfl

omit [Fintype I] in
@[simp] theorem paperNormalizedRightWordColumns_cons_dot (A : I→F→L[ℝ] F) (w : I→F)
    (i : I) (s : List I) (v : I→ℝ) :
    paperNormalizedRightWordColumnsDot A w (i::s) v =
      v i • w i + A i (paperNormalizedRightWordColumnsDot A w s v) := rfl

end Wigner.SupplementPV.AnalyticWordControlDot

namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot Matrix Set
open scoped Matrix.Norms.Operator Topology ContDiff
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

def paperActualMatrixWordDot {d : ℕ} {I : Type*} (s : List I) (Z : I→ℝ→Mat d) (p : I→ℝ) : Mat d :=
  List.rec 1 (fun i _ tail=>Z i (p i)*tail) s

@[simp] theorem paperActualMatrixWord_nil_dot {d : ℕ} {I : Type*} (Z : I→ℝ→Mat d) (p : I→ℝ) :
    paperActualMatrixWordDot [] Z p=1 := rfl

@[simp] theorem paperActualMatrixWord_cons_dot {d : ℕ} {I : Type*} (i : I) (s : List I)
    (Z : I→ℝ→Mat d) (p : I→ℝ) :
    paperActualMatrixWordDot (i::s) Z p=Z i (p i)*paperActualMatrixWordDot s Z p := rfl

theorem paperActualMatrixWord_isUnit_dot {d : ℕ} {I : Type*} (s : List I) (Z : I→ℝ→Mat d) (p : I→ℝ)
    (hU : ∀ i∈s,IsUnit (Z i (p i))) : IsUnit (paperActualMatrixWordDot s Z p) := by
  induction s with
  | nil => simpa only [paperActualMatrixWord_nil_dot] using (isUnit_one : IsUnit (1:Mat d))
  | cons i s ih =>
    exact (hU i (by simp)).mul (ih (fun j hj=>hU j (List.mem_cons_of_mem _ hj)))

theorem paperActualMatrixWord_analyticAt_dot {d : ℕ} {I : Type*} [Fintype I]
    (s : List I) (Z : I→ℝ→Mat d) (p : I→ℝ)
    (hZ : ∀ i∈s,AnalyticAt ℝ (Z i) (p i)) :
    AnalyticAt ℝ (paperActualMatrixWordDot s Z) p := by
  induction s with
  | nil => exact analyticAt_const
  | cons i s ih =>
    exact ((hZ i (by simp)).comp_of_eq ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I => ℝ) i).analyticAt p) rfl).mul
      (ih (fun j hj=>hZ j (List.mem_cons_of_mem _ hj)))

variable {d m : ℕ} (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin m) ℝ G)
    (q : Mat d→ₗ[ℝ] G) (hq : ∀ v : G,q (v:Mat d)=v)

include hq
/-- Actual right adjoint reconstruction, using only the
actual preservation of the generated Lie subspace. -/
theorem paperActualBasisRightAdjoint_embedding_dot (z : Mat d)
    (hPreserve : ∀ v∈G,z*v*z⁻¹∈G) (a : Fin m→ℝ) :
    paperBasisAmbientEmbeddingDot G b (paperActualBasisRightAdjointDot G b q z a) =
      z*paperBasisAmbientEmbeddingDot G b a*z⁻¹ := by
  rw [paperActualBasisRightAdjoint_apply_dot]
  exact paperBasisEmbedding_coordinate_mem_dot G b q hq _
    (hPreserve _ (b.equivFun.symm a).property)

def paperActualMatrixWordRightColumnsDot {I : Type*} [Fintype I]
    (s : List I) (Z : I→ℝ→Mat d) (p : I→ℝ) :
    (I→ℝ)→L[ℝ] (Fin m→ℝ) :=
  paperNormalizedRightWordColumnsDot
    (fun i=>paperActualBasisRightAdjointDot G b q (Z i (p i)))
    (fun i=>paperBasisAmbientCoordinateDot G b q (paperMatrixRightBodyDot (Z i) (p i))) s

/-- The actual word derivative along the true affine
parameter line. The normalized column formula reconstructs
its exact right logarithmic derivative in the genuine G. -/
theorem paperActualMatrixWord_line_deriv_dot {I : Type*} [Fintype I]
    (s : List I) (Z : I→ℝ→Mat d) (p v : I→ℝ)
    (hZ : ∀ i∈s,DifferentiableAt ℝ (Z i) (p i))
    (hU : ∀ i∈s,IsUnit (Z i (p i)))
    (hW : ∀ i∈s,paperMatrixRightBodyDot (Z i) (p i)∈G)
    (hPreserve : ∀ i∈s,∀ w∈G, Z i (p i)*w*(Z i (p i))⁻¹∈G) :
    HasDerivAt (fun t : ℝ=>paperActualMatrixWordDot s Z (p+t•v))
      (paperBasisAmbientEmbeddingDot G b (paperActualMatrixWordRightColumnsDot G b q s Z p v)*
        paperActualMatrixWordDot s Z p) 0 := by
  induction s with
  | nil =>
    simpa only [paperActualMatrixWordRightColumnsDot,paperNormalizedRightWordColumns_nil_dot,
      FunLike.coe_zero,Pi.zero_apply,map_zero,paperActualMatrixWord_nil_dot,Matrix.zero_mul] using!
      (hasDerivAt_const (0:ℝ) (1:Mat d))
  | cons i s ih =>
    let z := Z i (p i)
    let T := paperActualMatrixWordDot s Z p
    let E := paperBasisAmbientEmbeddingDot G b
    let C := paperBasisAmbientCoordinateDot G b q
    let w := paperMatrixRightBodyDot (Z i) (p i)
    let a := paperActualMatrixWordRightColumnsDot G b q s Z p v
    have hZi := hZ i (by simp)
    have hUi := hU i (by simp)
    have hWi := hW i (by simp)
    have hPi := hPreserve i (by simp)
    have hInner : HasDerivAt (fun t : ℝ=>p i+t*v i) (v i) 0 := by
      simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (p i)
    have hAtom := hZi.hasDerivAt.scomp_of_eq 0 hInner (by simp : p i = p i+0*v i)
    have hAtom' : HasDerivAt (fun t : ℝ=>Z i ((p+t•v) i)) (v i • deriv (Z i) (p i)) 0 := by
      simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,zero_mul,add_zero] using! hAtom
    have hTail := ih (fun j hj=>hZ j (List.mem_cons_of_mem _ hj))
      (fun j hj=>hU j (List.mem_cons_of_mem _ hj))
      (fun j hj=>hW j (List.mem_cons_of_mem _ hj))
      (fun j hj=>hPreserve j (List.mem_cons_of_mem _ hj))
    have hProd := hAtom'.mul hTail
    simp only [zero_smul,add_zero] at hProd
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp hUi
    have hDeriv : deriv (Z i) (p i)=w*z := by
      dsimp only [w,z,paperMatrixRightBodyDot]
      rw [mul_assoc,Matrix.nonsing_inv_mul _ hd,Matrix.mul_one]
    have hEw : E (C w)=w := paperBasisEmbedding_coordinate_mem_dot G b q hq w hWi
    have hEa : E (paperActualBasisRightAdjointDot G b q z a)=z*E a*z⁻¹ :=
      paperActualBasisRightAdjoint_embedding_dot G b q hq z hPi a
    have hEq : (v i • deriv (Z i) (p i))*T+z*(E a*T)=
        E (paperActualMatrixWordRightColumnsDot G b q (i::s) Z p v)*(z*T) := by
      rw [hDeriv,paperActualMatrixWordRightColumnsDot,paperNormalizedRightWordColumns_cons_dot,map_add,map_smul]
      change (v i • (w*z))*T+z*(E a*T) =
        (v i • E (C w)+E (paperActualBasisRightAdjointDot G b q z a))*(z*T)
      rw [hEw,hEa,add_mul]
      have hc : (z*E a*z⁻¹)*(z*T)=z*(E a*T) := by
        calc
          _ = z*E a*(z⁻¹*z)*T := by noncomm_ring
          _ = _ := by rw [Matrix.nonsing_inv_mul _ hd,Matrix.mul_one]; noncomm_ring
      rw [hc,smul_mul_assoc,smul_mul_assoc,mul_assoc]
    rw [hEq] at hProd
    exact hProd

/-- The full actual Fréchet derivative applied to an arbitrary
parameter direction. No chart derivative is assumed. -/
theorem paperActualMatrixWord_fderiv_dot {I : Type*} [Fintype I]
    (s : List I) (Z : I→ℝ→Mat d) (p v : I→ℝ)
    (hZ : ∀ i∈s,AnalyticAt ℝ (Z i) (p i))
    (hU : ∀ i∈s,IsUnit (Z i (p i)))
    (hW : ∀ i∈s,paperMatrixRightBodyDot (Z i) (p i)∈G)
    (hPreserve : ∀ i∈s,∀ w∈G,Z i (p i)*w*(Z i (p i))⁻¹∈G) :
    fderiv ℝ (paperActualMatrixWordDot s Z) p v =
      paperBasisAmbientEmbeddingDot G b (paperActualMatrixWordRightColumnsDot G b q s Z p v)*
        paperActualMatrixWordDot s Z p := by
  have hLine : HasDerivAt (fun t : ℝ=>p+t•v) v 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
  have h := (paperActualMatrixWord_analyticAt_dot s Z p hZ).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine (by simp : p = p+(0:ℝ)•v)
  have h' := paperActualMatrixWord_line_deriv_dot G b q hq s Z p v
    (fun i hi=>(hZ i hi).differentiableAt) hU hW hPreserve
  exact h.unique h'

omit hq
/-- The actual ambient reconstruction for moving left shifts.
No bound or invertibility of V is assumed or used. -/
def paperActualMovingWordReconstructionDot (h w : Mat d) : (Fin m→ℝ)→L[ℝ] Mat d :=
  (ContinuousLinearMap.mulLeftRight ℝ (Mat d) h w).comp (paperBasisAmbientEmbeddingDot G b)

@[simp] theorem paperActualMovingWordReconstruction_apply_dot (h w : Mat d) (a : Fin m→ℝ) :
    paperActualMovingWordReconstructionDot G b h w a =
      h*paperBasisAmbientEmbeddingDot G b a*w := by
  rfl

include hq
/-- Exact two derivative identities used by the moving
translation receiver. Q(s,p)=h(s)·word(p); the right-log
columns W depend only on p, and the left-log time direction
u depends only on s. -/
theorem paperActualMovingWord_derivative_reconstruction_dot {I : Type*} [Fintype I]
    (s : List I) (Z : I→ℝ→Mat d) (h : ℝ→Mat d) (t : ℝ) (p v : I→ℝ)
    (hh : DifferentiableAt ℝ h t) (hhu : IsUnit (h t)) (hhd : paperMatrixLeftBodyDot h t∈G)
    (hZ : ∀ i∈s,AnalyticAt ℝ (Z i) (p i))
    (hU : ∀ i∈s,IsUnit (Z i (p i)))
    (hW : ∀ i∈s,paperMatrixRightBodyDot (Z i) (p i)∈G)
    (hPreserve : ∀ i∈s,∀ w∈G,Z i (p i)*w*(Z i (p i))⁻¹∈G) :
    let w := paperActualMatrixWordDot s Z p
    let V := paperActualMovingWordReconstructionDot G b (h t) w
    deriv (fun u=>h u*w) t=V (paperBasisAmbientCoordinateDot G b q (paperMatrixLeftBodyDot h t)) ∧
    fderiv ℝ (fun x=>h t*paperActualMatrixWordDot s Z x) p v =
      V (paperActualMatrixWordRightColumnsDot G b q s Z p v) := by
  dsimp only
  constructor
  · erw [(hh.hasDerivAt.mul_const _).deriv,paperActualMovingWordReconstruction_apply_dot,
      paperBasisEmbedding_coordinate_mem_dot G b q hq _ hhd]
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp hhu
    unfold paperMatrixLeftBodyDot
    rw [←mul_assoc,Matrix.mul_nonsing_inv _ hd,Matrix.one_mul]
  · let L := ContinuousLinearMap.mul ℝ (Mat d) (h t)
    have hD := (paperActualMatrixWord_analyticAt_dot s Z p hZ).differentiableAt
    have he := (L.hasFDerivAt.comp p hD.hasFDerivAt).fderiv
    change fderiv ℝ (fun x=>h t*paperActualMatrixWordDot s Z x) p =
      L.comp (fderiv ℝ (paperActualMatrixWordDot s Z) p) at he
    erw [he,ContinuousLinearMap.comp_apply,paperActualMatrixWord_fderiv_dot G b q hq s Z p v hZ hU hW hPreserve,
      paperActualMovingWordReconstruction_apply_dot]
    exact (mul_assoc _ _ _).symm

#print axioms paperActualMatrixWord_isUnit_dot
#print axioms paperActualMatrixWord_analyticAt_dot
#print axioms paperActualBasisRightAdjoint_embedding_dot
#print axioms paperActualMatrixWord_line_deriv_dot
#print axioms paperActualMatrixWord_fderiv_dot
#print axioms paperActualMovingWordReconstruction_apply_dot
#print axioms paperActualMovingWord_derivative_reconstruction_dot
end Flandrin.Graph
