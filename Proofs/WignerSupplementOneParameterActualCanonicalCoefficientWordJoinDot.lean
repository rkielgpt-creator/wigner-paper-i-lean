module
public import WignerSupplementOneParameterActualSignedAtomsGeomSeriesDot
public import WignerSupplementOneParameterActualCanonicalScaledMatrixJetsDot
public import WignerSupplementActualWordCoefficientCompactDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Finset Matrix Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology Matrix BigOperators

section Literal
variable {I F : Type*} [DecidableEq I]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In the existing generic right-column recursion, a coordinate
direction not occurring in the literal word has zero derivative. -/
theorem oneParamRecursiveWordColumn_single_notMem_dot
    (A : I→F→L[ℝ]F) (w : I→F) (s : List I) (i : I) (hi : i∉s) :
    paperNormalizedRightWordColumnsDot A w s (Pi.single i (1:ℝ))=0 := by
  induction s with
  | nil => simp
  | cons j s ih =>
    have hji : j≠i := by intro h; apply hi; simp [h]
    have hs : i∉s := fun h=>hi (List.mem_cons_of_mem _ h)
    rw [paperNormalizedRightWordColumns_cons_dot,Pi.single_eq_of_ne hji,zero_smul,ih hs,map_zero,add_zero]

/-- The existing right-column recursion at one independent
coordinate is exactly the ordered prefix adjoint times that
factor's right body. No other occurrence is silently removed. -/
theorem oneParamRecursiveWordColumn_single_split_dot
    (A : I→F→L[ℝ]F) (w : I→F) (pre suf : List I) (i : I)
    (hPre : i∉pre) (hSuf : i∉suf) :
    paperNormalizedRightWordColumnsDot A w (pre++i::suf) (Pi.single i (1:ℝ))=
      (pre.foldr (fun j B=>(A j).comp B) (ContinuousLinearMap.id ℝ F)) (w i) := by
  induction pre with
  | nil =>
    rw [List.nil_append,paperNormalizedRightWordColumns_cons_dot,Pi.single_eq_same,one_smul,
      oneParamRecursiveWordColumn_single_notMem_dot A w suf i hSuf,map_zero,add_zero]
    rfl
  | cons j pre ih =>
    have hji : j≠i := by intro h; apply hPre; simp [h]
    have hp : i∉pre := fun h=>hPre (List.mem_cons_of_mem _ h)
    rw [List.cons_append,paperNormalizedRightWordColumns_cons_dot,Pi.single_eq_of_ne hji,zero_smul,zero_add,ih hp]
    rfl

end Literal

section Intrinsic
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A list of actual signed coordinate factors, read through
their underlying independent coordinate indices, gives
exactly the same ordered adjoint product. -/
theorem oneParamCoordinateOperatorWord_map_factors_dot {N : ℕ}
    (R U : ℝ→F→L[ℝ]F) (A : Fin N→F→L[ℝ]F) (pre : List (Bool×Fin N)) (x : Fin N→ℝ)
    (hA : ∀ a∈pre,A a.2=oneParamSignedOperatorFactorDot R U (a.1,x a.2)) :
    ((pre.map Prod.snd).foldr (fun j B=>(A j).comp B) (ContinuousLinearMap.id ℝ F))=
      oneParamCoordinateOperatorWordDot R U pre x := by
  induction pre with
  | nil => rfl
  | cons a pre ih =>
    change (A a.2).comp
      ((pre.map Prod.snd).foldr (fun j B=>(A j).comp B) (ContinuousLinearMap.id ℝ F))=
      (oneParamSignedOperatorFactorDot R U (a.1,x a.2)).comp (oneParamCoordinateOperatorWordDot R U pre x)
    rw [hA a (by simp),ih (fun k hk=>hA k (List.mem_cons_of_mem _ hk))]

/-- Exact literal join of the generic analytic word recursion
to the actual intrinsic canonical full right columns. A true
positive factor's right body is Rv; the true inverse body's
right logarithmic derivative is -v by U·R=1 on the actual
physical clock. The actual rates are τ aᵢ, the common affine
argument is τ xᵢ, and the derivative direction τ eᵢ contributes
the outer clock once. -/
theorem oneParamCanonicalRightColumn_recursive_dot {N : ℕ}
    (R U : ℝ→F→L[ℝ]F) (v : ℝ→F) (b : Fin N→Bool)
    (rates a x : Fin N→ℝ) (τ : ℝ) (hRates : ∀ i,rates i=τ*a i)
    (hInv : ∀ i,(U (rates i*x i)).comp (R (rates i*x i))=ContinuousLinearMap.id ℝ F)
    (i : Fin N) :
    let A := fun j=>oneParamContractedAdjointAtomDot R U (b j) (a j) (τ*x j)
    let w := fun j=>oneParamContractedRightBodyAtomDot R v (b j) (a j) (τ*x j)
    paperNormalizedRightWordColumnsDot A w (List.ofFn (fun j : Fin N=>j))
      (τ • Pi.single i (1:ℝ))=oneParamCanonicalNormalizedRightColumnDot R U v b rates x i := by
  let A := fun j=>oneParamContractedAdjointAtomDot R U (b j) (a j) (τ*x j)
  let w := fun j=>oneParamContractedRightBodyAtomDot R v (b j) (a j) (τ*x j)
  let y := oneParamCanonicalScaleMapDot rates x
  let pre := oneParamCanonicalWordPrefixDot b i
  let suf := oneParamCanonicalWordSuffixDot b i
  obtain ⟨hSplit,hPre,hSuf⟩ := oneParamCanonicalWord_split_dot b i
  have hIdx : (oneParamCanonicalWordIndicesDot b).map Prod.snd=List.ofFn (fun j : Fin N=>j) := by
    rw [oneParamCanonicalWordIndicesDot,List.map_ofFn]
    rfl
  have hList : List.ofFn (fun j : Fin N=>j)=pre.map Prod.snd++i::suf.map Prod.snd := by
    rw [←hIdx,hSplit,List.map_append,List.map_cons]
  have hPre' : i∉pre.map Prod.snd := by
    intro hi
    obtain ⟨j,hj,hji⟩ := List.mem_map.mp hi
    exact hPre j hj hji
  have hSuf' : i∉suf.map Prod.snd := by
    intro hi
    obtain ⟨j,hj,hji⟩ := List.mem_map.mp hi
    exact hSuf j hj hji
  have hSign (j : Bool×Fin N) (hj : j∈pre) : j.1=b j.2 := by
    have h : j∈oneParamCanonicalWordIndicesDot b := by
      rw [hSplit]
      exact List.mem_append_left _ hj
    rw [oneParamCanonicalWordIndicesDot] at h
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp h
    rfl
  have hClock (j : Fin N) : a j*(τ*x j)=y j := by
    change a j*(τ*x j)=rates j*x j
    rw [hRates j]
    ring
  have hA (j : Bool×Fin N) (hj : j∈pre) :
      A j.2=oneParamSignedOperatorFactorDot R U (j.1,y j.2) := by
    change (if b j.2 then R (a j.2*(τ*x j.2)) else U (a j.2*(τ*x j.2)))=_
    rw [hClock,hSign j hj]
    rfl
  have hOp := oneParamCoordinateOperatorWord_map_factors_dot R U A pre y hA
  let body := oneParamSignedOperatorFactorDot R U (b i,y i) (oneParamCoordinateSignedBodyDot R v (b i) i y)
  have hBody : body=(if b i then R (y i) (v (y i)) else -(v (y i))) := by
    cases hb : b i with
    | true => simp [body,oneParamSignedOperatorFactorDot,oneParamCoordinateSignedBodyDot,hb]
    | false =>
      have h := DFunLike.congr_fun (hInv i) (v (rates i*x i))
      change U (rates i*x i) (R (rates i*x i) (v (rates i*x i)))=v (rates i*x i) at h
      have h' : U (y i) (R (y i) (v (y i)))=v (y i) := by
        simpa only [y,oneParamCanonicalScaleMap_apply_dot] using h
      simp [body,oneParamSignedOperatorFactorDot,oneParamCoordinateSignedBodyDot,hb,h']
  have hw : w i=a i • body := by
    change a i • (if b i then R (a i*(τ*x i)) (v (a i*(τ*x i))) else -(v (a i*(τ*x i))))=_
    rw [hClock,←hBody]
  change paperNormalizedRightWordColumnsDot A w (List.ofFn (fun j : Fin N=>j)) (τ • Pi.single i (1:ℝ))=_
  rw [map_smul,hList,oneParamRecursiveWordColumn_single_split_dot A w _ _ i hPre' hSuf',hOp,hw,map_smul,
    smul_smul,←hRates i]
  rfl

end Intrinsic

section Coefficients

/-- True ordinary Taylor coefficients of each literal signed
contracted atom. The rate varies in the array, not in the
fixed geometry's affine coordinate map. -/
def oneParamCanonicalAtomCoefficientArrayDot {d M : ℕ}
    (R U : ℝ→(Fin d→ℝ)→L[ℝ](Fin d→ℝ)) (v : ℝ→Fin d→ℝ)
    (b : Fin M→Bool) (a : Fin M→ℝ) : PaperWordCoefficientArrayDot (Fin M) (Fin d→ℝ) :=
  ((fun i=>ordinaryTaylorCoeffDot (oneParamContractedAdjointAtomDot R U (b i) (a i))),
    (fun i=>ordinaryTaylorCoeffDot (oneParamContractedRightBodyAtomDot R v (b i) (a i))))

/-- Coefficient-generated actual canonical right matrix. The
generic row-column grammar receives the complete literal
word, fixed affine τ-coordinate arguments and fixed τ-scaled
basis directions; both physical scalings are now explicit. -/
def oneParamCanonicalCoefficientWordMatrixDot {d M : ℕ} (τ : ℝ)
    (θ : PaperWordCoefficientArrayDot (Fin M) (Fin d→ℝ)) (x : Fin M→ℝ) :
    Matrix (Fin d) (Fin M) ℝ :=
  fun j i=>paperCoefficientWordColumnDot
    (fun k (z : PaperWordCoefficientArrayDot (Fin M) (Fin d→ℝ))=>z.1 k)
    (fun k (z : PaperWordCoefficientArrayDot (Fin M) (Fin d→ℝ))=>z.2 k)
    (fun _=>0) (fun k=>τ • (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin M=>ℝ) k))
    (List.ofFn (fun k : Fin M=>k)) (τ • Pi.single i (1:ℝ)) θ x j

/-- The coefficient-generated matrix is exactly the actual
complete intrinsic right matrix wherever the true signed
atom coefficient sums represent the actual fields. This is
the literal bridge before any coefficient closure is taken. -/
theorem oneParamCanonicalCoefficientWordMatrix_actual_eq_dot {d M : ℕ}
    (R U : ℝ→(Fin d→ℝ)→L[ℝ](Fin d→ℝ)) (v : ℝ→Fin d→ℝ)
    (b : Fin M→Bool) (rates a x : Fin M→ℝ) (τ : ℝ)
    (hRates : ∀ i,rates i=τ*a i)
    (hInv : ∀ i,(U (rates i*x i)).comp (R (rates i*x i))=ContinuousLinearMap.id ℝ _)
    (hA : ∀ i,(paperScalarCoefficientFormalSeriesDot (ordinaryTaylorCoeffDot
        (oneParamContractedAdjointAtomDot R U (b i) (a i)))).sum (τ*x i)=
      oneParamContractedAdjointAtomDot R U (b i) (a i) (τ*x i))
    (hw : ∀ i,(paperScalarCoefficientFormalSeriesDot (ordinaryTaylorCoeffDot
        (oneParamContractedRightBodyAtomDot R v (b i) (a i)))).sum (τ*x i)=
      oneParamContractedRightBodyAtomDot R v (b i) (a i) (τ*x i)) :
    oneParamCanonicalCoefficientWordMatrixDot τ (oneParamCanonicalAtomCoefficientArrayDot R U v b a) x=
      oneParamCanonicalNormalizedRightMatrixDot R U v b rates x := by
  let θ := oneParamCanonicalAtomCoefficientArrayDot R U v b a
  let A := fun i=>oneParamContractedAdjointAtomDot R U (b i) (a i) (τ*x i)
  let w := fun i=>oneParamContractedRightBodyAtomDot R v (b i) (a i) (τ*x i)
  have hA' : (fun i : Fin M=>(paperScalarCoefficientFormalSeriesDot (θ.1 i)).sum
      (0+(τ • (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin M=>ℝ) i)) x))=A := by
    funext i
    change (paperScalarCoefficientFormalSeriesDot (ordinaryTaylorCoeffDot
      (oneParamContractedAdjointAtomDot R U (b i) (a i)))).sum (0+τ*x i)=_
    rw [zero_add,hA i]
  have hw' : (fun i : Fin M=>(paperScalarCoefficientFormalSeriesDot (θ.2 i)).sum
      (0+(τ • (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin M=>ℝ) i)) x))=w := by
    funext i
    change (paperScalarCoefficientFormalSeriesDot (ordinaryTaylorCoeffDot
      (oneParamContractedRightBodyAtomDot R v (b i) (a i)))).sum (0+τ*x i)=_
    rw [zero_add,hw i]
  ext j i
  change paperCoefficientWordColumnDot
    (fun k (z : PaperWordCoefficientArrayDot (Fin M) (Fin d→ℝ))=>z.1 k)
    (fun k (z : PaperWordCoefficientArrayDot (Fin M) (Fin d→ℝ))=>z.2 k)
    (fun _=>0) (fun k=>τ • (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin M=>ℝ) k))
    (List.ofFn (fun k : Fin M=>k)) (τ • Pi.single i (1:ℝ)) θ x j=
      oneParamCanonicalNormalizedRightColumnDot R U v b rates x i j
  unfold paperCoefficientWordColumnDot
  rw [hA',hw']
  exact congrArg (fun z : Fin d→ℝ=>z j)
    (oneParamCanonicalRightColumn_recursive_dot R U v b rates a x τ hRates hInv i)

end Coefficients

#check oneParamRecursiveWordColumn_single_notMem_dot
#print axioms oneParamRecursiveWordColumn_single_notMem_dot
#check oneParamRecursiveWordColumn_single_split_dot
#print axioms oneParamRecursiveWordColumn_single_split_dot
#check oneParamCoordinateOperatorWord_map_factors_dot
#print axioms oneParamCoordinateOperatorWord_map_factors_dot
#check oneParamCanonicalRightColumn_recursive_dot
#print axioms oneParamCanonicalRightColumn_recursive_dot
#check oneParamCanonicalAtomCoefficientArrayDot
#print axioms oneParamCanonicalAtomCoefficientArrayDot
#check oneParamCanonicalCoefficientWordMatrixDot
#print axioms oneParamCanonicalCoefficientWordMatrixDot
#check oneParamCanonicalCoefficientWordMatrix_actual_eq_dot
#print axioms oneParamCanonicalCoefficientWordMatrix_actual_eq_dot

end Wigner.Supplement51.Parametric
