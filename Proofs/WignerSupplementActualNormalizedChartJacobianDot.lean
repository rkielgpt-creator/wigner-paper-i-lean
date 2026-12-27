module
public import WignerSupplementActualFrameBasisAdDot

@[expose] public section

/-! Literal normalized second-kind chart differential. The
normalized coordinate Jacobian is constructed from the exact
suffix adjoint operators of the actual ordered exponential
word. Its joint analytic dependence on normalized bracket
operators and coordinates is explicit, and it is identity
at the coordinate origin for every normalized array. -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot Matrix Filter Set NormedSpace
open scoped Matrix.Norms.Operator Topology ContDiff BigOperators
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem paperNormalizedAdjointWord_at_zero_dot {I : Type*} (K : I → E →L[ℝ] E) (s : List I) :
    paperNormalizedAdjointWordDot K (fun _ => 0) s = 1 := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [paperNormalizedAdjointWord_cons_dot,ih,zero_smul,exp_zero,mul_one]

def paperNormalizedChartJacDot {I : Type*} (K : I → E →L[ℝ] E) (e : I → E)
    (a : I → E →L[ℝ] ℝ) (s : List I) (c : E) : E →L[ℝ] E :=
  List.rec 0 (fun i tail J =>
    (paperNormalizedAdjointWordDot K (fun j => a j c) tail).comp ((a i).smulRight (e i))+J) s

@[simp] theorem paperNormalizedChartJac_nil_dot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {I : Type*} (K : I → E →L[ℝ] E)
    (e : I → E) (a : I → E →L[ℝ] ℝ) (c : E) :
    paperNormalizedChartJacDot K e a [] c=0 := rfl

@[simp] theorem paperNormalizedChartJac_cons_dot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {I : Type*} (K : I → E →L[ℝ] E)
    (e : I → E) (a : I → E →L[ℝ] ℝ) (i : I) (s : List I) (c : E) :
    paperNormalizedChartJacDot K e a (i::s) c =
      (paperNormalizedAdjointWordDot K (fun j => a j c) s).comp ((a i).smulRight (e i))+
        paperNormalizedChartJacDot K e a s c := rfl

/-- Analyticity in the actual normalized adjoint arrays and the
coordinate vector, independently of an ambient matrix frame. -/
theorem paperNormalizedAdjointWord_joint_analytic_dot {I : Type*} [Fintype I]
    (a : I → E →L[ℝ] ℝ) (s : List I) (w : (I → E →L[ℝ] E)×E) :
    AnalyticAt ℝ (fun p : (I → E →L[ℝ] E)×E =>
      paperNormalizedAdjointWordDot p.1 (fun j => a j p.2) s) w := by
  induction s with
  | nil => exact analyticAt_const
  | cons i s ih =>
    have hK : AnalyticAt ℝ (fun p : (I → E →L[ℝ] E)×E => p.1 i) w :=
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (I → E →L[ℝ] E) E)).analyticAt w
    have ha : AnalyticAt ℝ (fun p : (I → E →L[ℝ] E)×E => a i p.2) w :=
      ((a i).comp (ContinuousLinearMap.snd ℝ (I → E →L[ℝ] E) E)).analyticAt w
    have he : AnalyticAt ℝ (fun p : (I → E →L[ℝ] E)×E => exp (a i p.2 • (-p.1 i))) w :=
      (NormedSpace.exp_analytic (𝕂:=ℝ) _).comp (ha.smul hK.neg)
    exact ih.mul he

theorem paperNormalizedChartJac_joint_analytic_dot {I : Type*} [Fintype I]
    (e : I → E) (a : I → E →L[ℝ] ℝ) (s : List I) (w : (I → E →L[ℝ] E)×E) :
    AnalyticAt ℝ (fun p : (I → E →L[ℝ] E)×E =>
      paperNormalizedChartJacDot p.1 e a s p.2) w := by
  induction s with
  | nil => exact analyticAt_const
  | cons i s ih =>
    exact ((paperNormalizedAdjointWord_joint_analytic_dot a s w).mul analyticAt_const).add ih

theorem paperNormalizedChartJac_zero_sum_dot {I : Type*} (K : I → E →L[ℝ] E)
    (e : I → E) (a : I → E →L[ℝ] ℝ) (s : List I) :
    paperNormalizedChartJacDot K e a s 0 = (s.map (fun i => (a i).smulRight (e i))).sum := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    have hAdj : paperNormalizedAdjointWordDot K (fun j => a j 0) s=1 := by
      simpa only [map_zero] using paperNormalizedAdjointWord_at_zero_dot K s
    rw [paperNormalizedChartJac_cons_dot,hAdj,ih]
    rfl

/-- Parameter space is only the finite array of normalized
endomorphisms of the coordinate space. -/
def paperStandardNormalizedChartJacDot {m : ℕ}
    (K : Fin m → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (c : Fin m → ℝ) :
    (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  paperNormalizedChartJacDot K (fun i => Pi.single i 1) (fun i => ContinuousLinearMap.proj i)
    (List.finRange m) c

theorem paperStandardNormalizedChartJac_zero_dot {m : ℕ}
    (K : Fin m → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    paperStandardNormalizedChartJacDot K 0=1 := by
  classical
  rw [paperStandardNormalizedChartJacDot,paperNormalizedChartJac_zero_sum_dot,←Fin.sum_univ_def]
  apply ContinuousLinearMap.ext
  intro x
  funext j
  simp [ContinuousLinearMap.smulRight_apply,Pi.single_apply]

theorem paperStandardNormalizedChartJac_joint_contDiff_dot (m : ℕ) :
    ContDiff ℝ 1 (fun p : (Fin m → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ))×(Fin m → ℝ) =>
      paperStandardNormalizedChartJacDot p.1 p.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  exact (paperNormalizedChartJac_joint_analytic_dot (fun i : Fin m => Pi.single i (1:ℝ))
    (fun i => ContinuousLinearMap.proj i) (List.finRange m) p).contDiffAt

/-- Actual left-body law along a line in the coordinate space.
The true product left log gives a suffix adjoint on each head
generator. Each actual suffix adjoint is identified by the
normalized exponential formula of checkpoint21. -/
theorem paperActualChartLine_leftBody_normalized_dot {d : ℕ} {I : Type*}
    (G : LieSubalgebra ℝ (Mat d)) (C : Mat d →L[ℝ] E)
    (s : List I) (z : I → Mat d) (K : I → E →L[ℝ] E)
    (a : I → E →L[ℝ] ℝ) (c v : E)
    (hz : ∀ i∈s,z i∈G) (hInt : ∀ i∈s, ∀ w∈G, C (z i*w-w*z i)=K i (C w)) :
    C (paperMatrixLeftBodyDot (fun t : ℝ =>
      paperBasisExpProductDot s z (fun i=>a i (c+t•v))) 0) =
        paperNormalizedChartJacDot K (fun i=>C (z i)) a s c v := by
  induction s with
  | nil =>
    have hconst : deriv (fun _ : ℝ => (1:Mat d)) 0 = 0 := (hasDerivAt_const _ _).deriv
    change C (paperMatrixLeftBodyDot (fun _ : ℝ => (1:Mat d)) 0)=0
    rw [paperMatrixLeftBodyDot,hconst,mul_zero,map_zero]
  | cons i s ih =>
    let α := fun j : I => fun t : ℝ => a j (c+t•v)
    let U := fun t : ℝ => exp (α i t•z i)
    let V := fun t : ℝ => paperBasisExpProductDot s z (fun j=>α j t)
    have hLine : HasDerivAt (fun t : ℝ => c+t•v) v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add c
    have hLine₀ : c+(0:ℝ)•v=c := by simp
    have hα (j : I) : AnalyticAt ℝ (α j) 0 := ((a j).analyticAt _).comp
      (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
    have hα' (j : I) : HasDerivAt (α j) (a j v) 0 := (a j).hasFDerivAt.comp_hasDerivAt 0 hLine
    have hHd : DifferentiableAt ℝ U 0 :=
      ((NormedSpace.exp_analytic (𝕂:=ℝ) _).comp ((hα i).smul analyticAt_const)).differentiableAt
    have hTd : DifferentiableAt ℝ V 0 :=
      (paperBasisExpProduct_analytic_dot s z α 0 (fun j _=>hα j)).differentiableAt
    have hHu : IsUnit (U 0) := NormedSpace.isUnit_exp _
    have hH : paperMatrixLeftBodyDot U 0 = a i v•z i := by
      rw [paperExpScalar_leftBody_dot (z i) (α i) 0 (hα' i).differentiableAt,(hα' i).deriv]
    have hHmem : paperMatrixLeftBodyDot U 0∈G := by
      rw [hH]; exact G.smul_mem _ (hz i (by simp))
    have hT₀ : V 0 = paperBasisExpProductDot s z (fun j=>a j c) := by
      simp only [V,α,hLine₀]
    have hTail : C (paperMatrixLeftBodyDot V 0) =
        paperNormalizedChartJacDot K (fun j=>C (z j)) a s c v :=
      ih (fun j hj=>hz j (List.mem_cons_of_mem _ hj))
        (fun j hj=>hInt j (List.mem_cons_of_mem _ hj))
    change C (paperMatrixLeftBodyDot (fun t=>U t*V t) 0)=_
    rw [paperMatrixLeftBody_mul_dot U V 0 hHd hTd hHu,map_add,hTail,hT₀]
    rw [paperNormalizedAdjointWord_eq_actual_dot G C s z K (fun j=>a j c)
      (fun j hj=>hz j (List.mem_cons_of_mem _ hj))
      (fun j hj=>hInt j (List.mem_cons_of_mem _ hj)) _ hHmem,hH,map_smul]
    rfl

/-- True actual Fréchet differential of the ordered matrix chart
is multiplication by the actual chart value and the ambient
embedding of the normalized Jacobian action. -/
theorem paperActualChart_fderiv_normalized_dot {d : ℕ} {I : Type*}
    (G : LieSubalgebra ℝ (Mat d)) (C : Mat d →L[ℝ] E) (emb : E →L[ℝ] Mat d)
    (hRec : ∀ x∈G, emb (C x)=x)
    (s : List I) (z : I → Mat d) (K : I → E →L[ℝ] E)
    (a : I → E →L[ℝ] ℝ) (c v : E)
    (hz : ∀ i∈s,z i∈G) (hInt : ∀ i∈s, ∀ w∈G, C (z i*w-w*z i)=K i (C w)) :
    let Φ := fun c => paperBasisExpProductDot s z (fun i=>a i c)
    fderiv ℝ Φ c v =
      Φ c*emb (paperNormalizedChartJacDot K (fun i=>C (z i)) a s c v) := by
  let Φ := fun c => paperBasisExpProductDot s z (fun i=>a i c)
  let α := fun j : I => fun t : ℝ => a j (c+t•v)
  let U := fun t : ℝ => Φ (c+t•v)
  have hΦ : AnalyticAt ℝ Φ c :=
    paperBasisExpProduct_analytic_dot s z (fun i x=>a i x) c (fun i _ => (a i).analyticAt c)
  have hLine : HasDerivAt (fun t : ℝ => c+t•v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add c
  have hLine₀ : c+(0:ℝ)•v=c := by simp
  have hD : deriv U 0 = fderiv ℝ Φ c v := by
    have h := hΦ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine hLine₀.symm
    exact h.deriv
  have hU₀ : U 0=Φ c := by simp only [U,hLine₀]
  have hMem : paperMatrixLeftBodyDot U 0∈G :=
    paperBasisExpProduct_leftBody_mem_dot G s z α 0 hz
      (fun i _ => ((a i).analyticAt _).comp (analyticAt_const.add (analyticAt_id.smul analyticAt_const)))
  have hNorm : C (paperMatrixLeftBodyDot U 0) =
      paperNormalizedChartJacDot K (fun i=>C (z i)) a s c v :=
    paperActualChartLine_leftBody_normalized_dot G C s z K a c v hz hInt
  have hInv : IsUnit (Φ c) := paperBasisExpProduct_isUnit_dot s z _
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hInv
  have he : emb (paperNormalizedChartJacDot K (fun i=>C (z i)) a s c v) =
      (Φ c)⁻¹*fderiv ℝ Φ c v := by
    rw [←hNorm,hRec _ hMem,paperMatrixLeftBodyDot,hU₀,hD]
  change fderiv ℝ Φ c v = Φ c*_
  rw [he,←mul_assoc,Matrix.mul_nonsing_inv _ hdet,Matrix.one_mul]

/-- Literal actual basis chart uses the standard normalized
Jacobian built only from its normalized commutator operators. -/
theorem paperActualBasisChart_fderiv_standardNormalized_dot {d m : ℕ}
    (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin m) ℝ G) (q : Mat d →ₗ[ℝ] G)
    (hq : ∀ z : G,q (z:Mat d)=z) (c v : Fin m → ℝ) :
    let Φ := fun a => paperBasisExpProductDot (List.finRange m) (fun i => (b i:Mat d)) a
    fderiv ℝ Φ c v =
      Φ c * paperBasisAmbientEmbeddingDot G b
        (paperStandardNormalizedChartJacDot (paperBasisAdOperatorDot b) c v) := by
  let C := paperBasisAmbientCoordinateDot G b q
  let emb := paperBasisAmbientEmbeddingDot G b
  have he : (fun i : Fin m => C (b i:Mat d)) = fun i => Pi.single i 1 := by
    funext i j
    change b.equivFun (q (b i:Mat d)) j = (Pi.single i 1 : Fin m → ℝ) j
    rw [hq,Module.Basis.equivFun_self]
    simp [Pi.single_apply,eq_comm]
  have h := paperActualChart_fderiv_normalized_dot G C emb
    (paperBasisEmbedding_coordinate_mem_dot G b q hq) (List.finRange m) (fun i=>(b i:Mat d))
    (paperBasisAdOperatorDot b) (fun i=>ContinuousLinearMap.proj i) c v
    (fun i _=>(b i).property) (fun i _=>paperBasisCoordinate_ad_intertwines_dot G b q hq i)
  dsimp only at h
  rw [he] at h
  exact h

#print axioms paperNormalizedAdjointWord_joint_analytic_dot
#print axioms paperNormalizedChartJac_joint_analytic_dot
#print axioms paperStandardNormalizedChartJac_zero_dot
#print axioms paperStandardNormalizedChartJac_joint_contDiff_dot
#print axioms paperActualChartLine_leftBody_normalized_dot
#print axioms paperActualChart_fderiv_normalized_dot
#print axioms paperActualBasisChart_fderiv_standardNormalized_dot
end Flandrin.Graph
