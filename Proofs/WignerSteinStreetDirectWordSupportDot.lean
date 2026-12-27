module
public import WignerSteinStreetPartialFieldsDot
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Operator.Mul

@[expose] public section
/-! Direct normalized scalar route support. The declarations below
are exact source bodies extracted from the earlier chart/radial
exploration, with no Picard/ODE or chart inverse required. Old
exploratory files remain archived unchanged; this is their precise
dependency-only alternative for the actual finite-product proof. -/
noncomputable section
namespace WignerPaperISteinStreet
open Matrix NormedSpace Asymptotics Filter
open scoped Matrix Matrix.Norms.Operator BigOperators NNReal ContDiff Topology

/- Exact source extraction from WignerSteinStreetAdaptedExponentialsDot.lean. -/
def Traceless (X : Aug) : Prop := X.1 0 0 + X.1 1 1 = 0

theorem gen_traceless (e : ℝ) (i : GI) : Traceless (gen e i) := by
  fin_cases i <;>
    simp [Traceless,gen,X1,Y1,X3,Y3,C11_eq,C12_eq,C21_eq,Z,D,E,bracket,
      A_entries,B_entries] <;> ring

theorem traceless_smul (r : ℝ) {X : Aug} (h : Traceless X) : Traceless (r • X) := by
  unfold Traceless at h ⊢
  simp only [Prod.smul_fst,Matrix.smul_apply,smul_eq_mul]
  rw [←mul_add,h,mul_zero]

theorem traceless_add {X Y : Aug} (hX : Traceless X) (hY : Traceless Y) :
    Traceless (X+Y) := by
  unfold Traceless at *
  simp only [Prod.fst_add,Matrix.add_apply]
  linarith

theorem traceless_zero : Traceless (0:Aug) := by simp [Traceless]

theorem traceless_sum {ι : Type*} (s : Finset ι) (f : ι → Aug)
    (h : ∀ i ∈ s, Traceless (f i)) : Traceless (∑ i ∈ s,f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [traceless_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact traceless_add (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem scaledGen_traceless (e δ η : ℝ) (i : GI) : Traceless (scaledGen e δ η i) :=
  traceless_smul _ (gen_traceless e i)

theorem bracket_traceless (X Y : Aug) : Traceless (augBracket X Y) := by
  simp [Traceless,augBracket,bracket,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem coord_inj_traceless {X Y : Aug} (hX : Traceless X) (hY : Traceless Y)
    (h : coord X = coord Y) : X = Y := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  simp only [coord,LinearMap.coe_mk,AddHom.coe_mk,Matrix.cons_val_zero] at h0 h1 h2 h3 h4
  unfold Traceless at hX hY
  apply Prod.ext
  · ext a b
    fin_cases a <;> fin_cases b <;> simp_all
    linarith
  · exact Prod.ext h3 h4

def reconstruct (e δ η : ℝ) (pick : Fin 5 → GI) : V5 →ₗ[ℝ] Aug where
  toFun z := ∑ i : Fin 5,z i • scaledGen e δ η (pick i)
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' r a := by simp [Finset.smul_sum,smul_smul]

theorem reconstruct_traceless (e δ η : ℝ) (pick : Fin 5 → GI) (z : V5) :
    Traceless (reconstruct e δ η pick z) := by
  change Traceless (∑ i : Fin 5, z i • scaledGen e δ η (pick i))
  exact traceless_sum Finset.univ _ (fun i _ => traceless_smul _ (scaledGen_traceless e δ η (pick i)))

theorem coord_reconstruct (e δ η : ℝ) (pick : Fin 5 → GI) (z : V5) :
    coord (reconstruct e δ η pick z) = frameMatrix e δ η pick *ᵥ z := by
  ext j
  simp only [reconstruct,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,frameMatrix,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem frameCoords_reconstruct (e δ η : ℝ) (pick : Fin 5 → GI)
    (hn : (frameMatrix e δ η pick).det ≠ 0) (z : V5) :
    frameCoords e δ η pick (reconstruct e δ η pick z) = z := by
  rw [frameCoords_apply,coord_reconstruct,Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),Matrix.one_mulVec]

theorem reconstruct_frameCoords (e δ η : ℝ) (pick : Fin 5 → GI)
    (hn : (frameMatrix e δ η pick).det ≠ 0) {z : Aug} (hz : Traceless z) :
    reconstruct e δ η pick (frameCoords e δ η pick z) = z := by
  apply coord_inj_traceless (reconstruct_traceless e δ η pick _) hz
  rw [coord_reconstruct,frameCoord_reconstruct e δ η pick hn]

theorem reconstruct_single (e δ η : ℝ) (pick : Fin 5 → GI) (i : Fin 5) :
    reconstruct e δ η pick (Pi.single i 1) = scaledGen e δ η (pick i) := by
  simp [reconstruct]

def adLin (X : Aug) : Aug →ₗ[ℝ] Aug where
  toFun Y := augBracket X Y
  map_add' U V := by
    apply Prod.ext
    · simp [augBracket,bracket,mul_add,add_mul]; abel
    · simp [augBracket]
  map_smul' r U := by
    apply Prod.ext
    · simp [augBracket,bracket,smul_sub]
    · simp [augBracket]



/- Exact source extraction from WignerSteinStreetSecondKindChartDot.lean. -/
def physicalConjugation (P Pinv V : Aug) : Aug :=
  (P.1*V.1*Pinv.1,V.2)



/- Exact source extraction from WignerSteinStreetChartVelocityDot.lean. -/
structure RightVelocityWithinAt (f : ℝ → Aug) (V : Aug) (s : Set ℝ) (t : ℝ) : Prop where
  matrix : HasDerivWithinAt (fun r => (f r).1) (V.1*(f t).1) s t
  center : HasDerivWithinAt (fun r => (f r).2) V.2 s t

/- Identical TVS entrywise derivative argument as the verified
at-point matrix product rule, now along the actual within-filter. -/
set_option backward.isDefEq.respectTransparency false in
theorem pi2_isLittleOTVS_filter_iff_dot (F : ℝ→Fin 2→Fin 2→ℝ)
    (g : ℝ→ℝ) (l : Filter ℝ) :
    F =o[ℝ;l] g ↔ ∀ i j,(fun s=>F s i j) =o[ℝ;l] g := by
  rw [Asymptotics.isLittleOTVS_pi]
  simp_rw [Asymptotics.isLittleOTVS_pi]

set_option backward.isDefEq.respectTransparency false in
theorem matrixHasDerivWithinAt_iff_entries_dot {f : ℝ→M} {f' : M} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt f f' s t ↔ ∀ i j,HasDerivWithinAt (fun r=>f r i j) (f' i j) s t := by
  simp only [hasDerivWithinAt_iff_hasFDerivWithinAt,hasFDerivWithinAt_iff_isLittleOTVS,
    ContinuousLinearMap.toSpanSingleton_apply]
  exact pi2_isLittleOTVS_filter_iff_dot
    (fun r i j=>f r i j-f t i j-(r-t)•f' i j) (fun r=>r-t) (𝓝[s] t)

set_option backward.isDefEq.respectTransparency false in
theorem matrixHasDerivWithinAt_mul_dot {f g : ℝ→M} {f' g' : M}
    {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f f' s t)
    (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun r=>f r*g r) (f'*g t+f t*g') s t := by
  apply matrixHasDerivWithinAt_iff_entries_dot.mpr
  intro i j
  have hF:=matrixHasDerivWithinAt_iff_entries_dot.mp hf
  have hG:=matrixHasDerivWithinAt_iff_entries_dot.mp hg
  have h0 : HasDerivWithinAt (fun r=>f r i 0*g r 0 j)
      (f' i 0*g t 0 j+f t i 0*g' 0 j) s t := (hF i 0).mul (hG 0 j)
  have h1 : HasDerivWithinAt (fun r=>f r i 1*g r 1 j)
      (f' i 1*g t 1 j+f t i 1*g' 1 j) s t := (hF i 1).mul (hG 1 j)
  have H := (h0.hasFDerivWithinAt.add h1.hasFDerivWithinAt).hasDerivWithinAt
  convert H using 1
  · funext r
    simp [Matrix.mul_apply,Fin.sum_univ_two]
  · simp [Matrix.mul_apply,Fin.sum_univ_two,ContinuousLinearMap.toSpanSingleton_apply]
    ring

theorem rightVelocity_const (X : Aug) (s : Set ℝ) (t : ℝ) :
    RightVelocityWithinAt (fun _ => X) 0 s t := by
  constructor
  · apply matrixHasDerivWithinAt_iff_entries_dot.mpr
    intro i j
    simpa using (hasDerivWithinAt_const t s (X.1 i j))
  · simpa using (hasDerivWithinAt_const t s X.2)

theorem mulVec_single_cols (A0 : M5) (v : V5) :
    A0 *ᵥ v = ∑ j : Fin 5, v j • (A0 *ᵥ Pi.single j 1) := by
  ext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec_single_one,
    Matrix.col,mulVec,dotProduct,Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro j _
  ring



/- Exact source extraction from WignerSteinStreetUniformODELiftDot.lean. -/
def entryLinear (i j : Fin 5) : M5 →ₗ[ℝ] ℝ where
  toFun F := F i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem matrix_entry_smooth {E0 : Type*} [NormedAddCommGroup E0] [NormedSpace ℝ E0]
    {f : E0 → M5} (hf : ContDiff ℝ ∞ f) (i j : Fin 5) :
    ContDiff ℝ ∞ (fun x => f x i j) :=
  (LinearMap.toContinuousLinearMap (entryLinear i j)).contDiff.comp hf

def oneEntry (i j : Fin 5) : M5 :=
  Matrix.of fun a b => if a=i ∧ b=j then 1 else 0

theorem matrix_expansion (F : M5) :
    F = ∑ i : Fin 5,∑ j : Fin 5,F i j • oneEntry i j := by
  ext a b
  simp [oneEntry,eq_comm,ite_and]
 
theorem matrix_smooth_of_entries {E0 : Type*} [NormedAddCommGroup E0] [NormedSpace ℝ E0]
    {f : E0 → M5} (h : ∀ i j, ContDiff ℝ ∞ (fun x => f x i j)) :
    ContDiff ℝ ∞ f := by
  rw [show f = fun x => ∑ i : Fin 5,∑ j : Fin 5,f x i j • oneEntry i j by
    funext x; exact matrix_expansion (f x)]
  exact ContDiff.sum (fun i _ => ContDiff.sum (fun j _ => (h i j).smul contDiff_const))

theorem det_smooth_of_matrix {E0 : Type*} [NormedAddCommGroup E0] [NormedSpace ℝ E0]
    {f : E0 → M5} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => (f x).det) := by
  simp_rw [Matrix.det_apply']
  exact ContDiff.sum (fun σ _ =>
    contDiff_const.mul (contDiff_prod (fun i _ => matrix_entry_smooth hf (σ i) i)))

theorem adjugate_smooth_of_matrix {E0 : Type*} [NormedAddCommGroup E0] [NormedSpace ℝ E0]
    {f : E0 → M5} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => (f x).adjugate) := by
  apply matrix_smooth_of_entries
  intro i j
  simp_rw [Matrix.adjugate_apply]
  apply det_smooth_of_matrix
  apply matrix_smooth_of_entries
  intro a b
  by_cases ha : a=j
  · subst a
    simpa [Matrix.updateRow_self] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : E0 => (Pi.single i 1 : V5) b))
  · simpa [Matrix.updateRow_ne ha] using matrix_entry_smooth hf a b

def matrixMulVecCLM : M5 →ₗ[ℝ] (V5 →L[ℝ] V5) where
  toFun U := LinearMap.toContinuousLinearMap U.mulVecLin
  map_add' U V := by ext z i; simp
  map_smul' r U := by ext z i; simp



/- Exact source extraction from WignerSteinStreetGammaAdjointDot.lean. -/
theorem gamma_inverse' (e δ η x y : ℝ) :
    groupMul (gammaInv e δ η x y) (gamma e δ η x y) = groupOne := by
  simpa [gammaInv] using gamma_inverse e δ η (-x) (-y)



/- Exact source extraction from WignerSteinStreetFullRadialLiftDot.lean. -/
structure GammaFactor where
  d : ℝ
  h : ℝ
  x : ℝ
  y : ℝ

def factorAt (e : ℝ) (a : GammaFactor) (t : ℝ) : Aug :=
  gamma e a.d a.h (t*a.x) (t*a.y)
def factorWord (e : ℝ) (t : ℝ) : List GammaFactor → Aug :=
  List.foldr (fun a v => groupMul (factorAt e a t) v) groupOne

theorem factorWord_cons_dot (e t : ℝ) (a : GammaFactor) (l : List GammaFactor) :
    factorWord e t (a::l) = groupMul (factorAt e a t) (factorWord e t l) := rfl

theorem factorWord_append (e t : ℝ) (l m : List GammaFactor) :
    factorWord e t (l++m) = groupMul (factorWord e t l) (factorWord e t m) := by
  induction l with
  | nil => simp [factorWord,one_groupMul]
  | cons a l ih => simp [factorWord_cons_dot,ih,groupMul_assoc]

theorem rightVelocity_mul {f g : ℝ→Aug} {V W Finv : Aug}
    {s : Set ℝ} {t : ℝ} (hf : RightVelocityWithinAt f V s t)
    (hg : RightVelocityWithinAt g W s t)
    (hi : groupMul Finv (f t)=groupOne) :
    RightVelocityWithinAt (fun r => groupMul (f r) (g r))
      (V+physicalConjugation (f t) Finv W) s t := by
  constructor
  · change HasDerivWithinAt (fun r=>(f r).1*(g r).1)
      ((V.1+(f t).1*W.1*Finv.1)*((f t).1*(g t).1)) s t
    have hI : Finv.1*(f t).1=(1:M) := congrArg Prod.fst hi
    have hcomp : ((f t).1*W.1*Finv.1)*((f t).1*(g t).1) =
        (f t).1*(W.1*(g t).1) := by
      calc
        _ = ((f t).1*W.1)*(Finv.1*(f t).1)*(g t).1 := by noncomm_ring
        _ = _ := by rw [hI,mul_one,mul_assoc]
    rw [add_mul,←mul_assoc V.1,hcomp]
    exact matrixHasDerivWithinAt_mul_dot hf.matrix hg.matrix
  · change HasDerivWithinAt (fun r=>(f r).2+(g r).2) (V.2+W.2) s t
    have hh := (hf.center.hasFDerivWithinAt.add hg.center.hasFDerivWithinAt).hasDerivWithinAt
    have he : ((fun r : ℝ=>(f r).2)+(fun r=>(g r).2)) = (fun r=>(f r).2+(g r).2) := by
      funext r; exact Pi.add_apply _ _ _
    rw [←he]
    have hD : ((ContinuousLinearMap.toSpanSingleton ℝ V.2 + ContinuousLinearMap.toSpanSingleton ℝ W.2) 1)=V.2+W.2 := by
      change (1:ℝ)•V.2+(1:ℝ)•W.2=V.2+W.2
      simp
    rw [hD] at hh
    exact hh

def blockFactors (δj ηj δk ηk : ℝ) (t : BlockParam) : List GammaFactor :=
  [⟨δj,ηj,-(t 0).1,-(t 0).2⟩,
   ⟨δk,ηk,(t 1).1,(t 1).2⟩,
   ⟨δk,ηk,-(t 2).1,-(t 2).2⟩,
   ⟨δj,ηj,(t 3).1,(t 3).2⟩]

def fullFactors (δj ηj δk ηk : ℝ) (t : FullParam) : List GammaFactor :=
  (List.finRange 5).flatMap fun i =>
    (List.finRange 4).flatMap fun j => blockFactors δj ηj δk ηk (t i j)

theorem factorWord_block_eq (e δj ηj δk ηk s : ℝ) (t : BlockParam) :
    factorWord e s (blockFactors δj ηj δk ηk t) =
      blockProduct e δj ηj δk ηk (s • t) := by
  simp [factorWord,blockFactors,factorAt,gammaInv,blockProduct,
    groupMul_one,groupMul_assoc,product4,mul_neg,Pi.smul_apply,smul_eq_mul]

theorem fullFactors_length (δj ηj δk ηk : ℝ) (t : FullParam) :
    (fullFactors δj ηj δk ηk t).length = 80 := by
  simp [fullFactors,blockFactors,List.finRange_succ]

theorem factorWord_full_eq (e δj ηj δk ηk s : ℝ) (t : FullParam) :
    factorWord e s (fullFactors δj ηj δk ηk t) =
      fullProduct e δj ηj δk ηk (s • t) := by
  simp [fullFactors,List.finRange_succ,factorWord_append,factorWord_block_eq,
    fullProduct,fourBlocks,groupMul_assoc,product5,product4]


#print axioms reconstruct_frameCoords
#print axioms frameCoords_reconstruct
#print axioms pi2_isLittleOTVS_filter_iff_dot
#print axioms matrixHasDerivWithinAt_iff_entries_dot
#print axioms matrixHasDerivWithinAt_mul_dot
#print axioms rightVelocity_const
#print axioms mulVec_single_cols
#print axioms matrix_smooth_of_entries
#print axioms det_smooth_of_matrix
#print axioms adjugate_smooth_of_matrix
#print axioms gamma_inverse'
#print axioms rightVelocity_mul
#print axioms factorWord_block_eq
#print axioms factorWord_full_eq
end WignerPaperISteinStreet
end
