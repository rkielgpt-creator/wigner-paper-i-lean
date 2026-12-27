module
public import WignerSupplementOneParameterActualMultivariateWordColumnJetsDot
public import Mathlib.Data.List.FinRange
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Group.Constructions

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set
open scoped Topology ContDiff BigOperators Ring

/-- Canonical finite ordered sign word: exactly one independent
coordinate for each physical factor, true meaning positive and
false the actual group inverse. -/
def oneParamCanonicalWordIndicesDot {N : ℕ} (b : Fin N→Bool) : List (Bool×Fin N) :=
  List.ofFn (fun i=>(b i,i))

def oneParamCanonicalWordPrefixDot {N : ℕ} (b : Fin N→Bool) (i : Fin N) : List (Bool×Fin N) :=
  (oneParamCanonicalWordIndicesDot b).take i.1

def oneParamCanonicalWordSuffixDot {N : ℕ} (b : Fin N→Bool) (i : Fin N) : List (Bool×Fin N) :=
  (oneParamCanonicalWordIndicesDot b).drop (i.1+1)

/-- Exact canonical ordered split and proof that neither frozen
subword uses the selected independent coordinate. This is an
actual finite list statement, not a supplied rank pattern. -/
theorem oneParamCanonicalWord_split_dot {N : ℕ} (b : Fin N→Bool) (i : Fin N) :
    oneParamCanonicalWordIndicesDot b =
      oneParamCanonicalWordPrefixDot b i++((b i,i)::oneParamCanonicalWordSuffixDot b i) ∧
    (∀ a∈oneParamCanonicalWordPrefixDot b i,a.2≠i) ∧
    (∀ a∈oneParamCanonicalWordSuffixDot b i,a.2≠i) := by
  let l := oneParamCanonicalWordIndicesDot b
  let pre := oneParamCanonicalWordPrefixDot b i
  let suf := oneParamCanonicalWordSuffixDot b i
  have hi : i.1<l.length := by simp [l,oneParamCanonicalWordIndicesDot]
  have hg : l[i.1]'hi=(b i,i) := by simp [l,oneParamCanonicalWordIndicesDot]
  have hSplit : l=pre++((b i,i)::suf) := by
    have h := List.take_append_drop i.1 l
    rw [List.drop_eq_getElem_cons hi,hg] at h
    exact h.symm
  have hN : l.Nodup := List.nodup_ofFn_ofInjective (fun a c h=>congrArg Prod.snd h)
  have hNP : (pre++(b i,i)::suf).Nodup := hSplit ▸ hN
  have hApp := List.nodup_append.mp hNP
  have hPre : (b i,i)∉pre := fun ha=>hApp.2.2 (b i,i) ha (b i,i) List.mem_cons_self rfl
  have hSuf : (b i,i)∉suf := (List.nodup_cons.mp hApp.2.1).1
  have hPivot (a : Bool×Fin N) (ha : a∈l) (ha' : a.2=i) : a=(b i,i) := by
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp ha
    have hji : j=i := (congrArg Prod.snd hj).trans ha'
    subst j
    exact hj.symm
  refine ⟨hSplit,?_,?_⟩
  · intro a ha ha'
    have haL : a∈l := by
      rw [hSplit]
      exact List.mem_append.mpr (Or.inl ha)
    exact hPre ((hPivot a haL ha') ▸ ha)
  · intro a ha ha'
    have haL : a∈l := by
      rw [hSplit]
      exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ ha))
    exact hSuf ((hPivot a haL ha') ▸ ha)

/-- If only one independent coordinate is moved, the literal time
array of either frozen subword is unchanged. -/
theorem oneParamCoordinateWordTimes_unchanged_dot {N : ℕ}
    (w : List (Bool×Fin N)) (i : Fin N) (x y : Fin N→ℝ)
    (hw : ∀ a∈w,a.2≠i) (hxy : ∀ j≠i,x j=y j) :
    oneParamCoordinateWordTimesDot w x=oneParamCoordinateWordTimesDot w y := by
  unfold oneParamCoordinateWordTimesDot
  apply List.map_congr_left
  intro a ha
  exact Prod.ext rfl (hxy a.2 (hw a ha))

/-- Actual coordinatewise scale change. Scales are literal and
fixed throughout differentiation. -/
def oneParamCanonicalScaleMapDot {N : ℕ} (d : Fin N→ℝ) : (Fin N→ℝ)→L[ℝ](Fin N→ℝ) :=
  ContinuousLinearMap.pi (fun i=>d i • ContinuousLinearMap.proj i)

theorem oneParamCanonicalScaleMap_apply_dot {N : ℕ} (d x : Fin N→ℝ) (i : Fin N) :
    oneParamCanonicalScaleMapDot d x i=d i*x i := rfl

theorem oneParamCanonicalScaleMap_norm_le_one_dot {N : ℕ} (d : Fin N→ℝ)
    (hd : ∀ i,d i∈Icc (0:ℝ) 1) :
    ‖oneParamCanonicalScaleMapDot d‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro i
  rw [oneParamCanonicalScaleMap_apply_dot,norm_mul,Real.norm_eq_abs,abs_of_nonneg (hd i).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hd i).2).trans (norm_le_pi_norm x i)

/-- Canonical actual physical inner word at a scaled vector of
independently varying coordinates. -/
def oneParamCanonicalPhysicalWordDot {G : Type*} [Group G] {N : ℕ}
    (h : ℝ→G) (b : Fin N→Bool) (d x : Fin N→ℝ) : G :=
  oneParamSignedLineWordDot h (oneParamCoordinateWordTimesDot (oneParamCanonicalWordIndicesDot b)
    (oneParamCanonicalScaleMapDot d x))

/-- Exact literal canonical word split at a chosen physical factor. -/
theorem oneParamCanonicalPhysicalWord_split_dot {G : Type*} [Group G] {N : ℕ}
    (h : ℝ→G) (b : Fin N→Bool) (d x : Fin N→ℝ) (i : Fin N) :
    let y := oneParamCanonicalScaleMapDot d x
    let P := oneParamSignedLineWordDot h (oneParamCoordinateWordTimesDot (oneParamCanonicalWordPrefixDot b i) y)
    let Q := oneParamSignedLineWordDot h (oneParamCoordinateWordTimesDot (oneParamCanonicalWordSuffixDot b i) y)
    oneParamCanonicalPhysicalWordDot h b d x =
      (P*oneParamSignedLineFactorDot h (b i,y i))*Q := by
  let y := oneParamCanonicalScaleMapDot d x
  let pre := oneParamCanonicalWordPrefixDot b i
  let suf := oneParamCanonicalWordSuffixDot b i
  have hSplit := (oneParamCanonicalWord_split_dot b i).1
  change oneParamSignedLineWordDot h (oneParamCoordinateWordTimesDot (oneParamCanonicalWordIndicesDot b) y)=_
  rw [hSplit]
  have hTimes : oneParamCoordinateWordTimesDot (pre++(b i,i)::suf) y=
      oneParamCoordinateWordTimesDot pre y++(b i,y i)::oneParamCoordinateWordTimesDot suf y := by
    simp only [oneParamCoordinateWordTimesDot,List.map_append,List.map_cons]
  rw [hTimes,oneParamSignedLineWord_append_dot]
  let PG := oneParamSignedLineWordDot h (oneParamCoordinateWordTimesDot pre y)
  let QG := oneParamSignedLineWordDot h (oneParamCoordinateWordTimesDot suf y)
  change PG*(oneParamSignedLineFactorDot h (b i,y i)*QG)=
    (PG*oneParamSignedLineFactorDot h (b i,y i))*QG
  rw [mul_assoc]

/-- Actual independent-coordinate variation of the canonical word.
The suffix and prefix are exactly frozen, and the selected
physical factor time changes by exactly d_i*z. -/
theorem oneParamCanonicalPhysicalWord_variation_dot {G : Type*} [Group G] {N : ℕ}
    (h : ℝ→G) (b : Fin N→Bool) (d x : Fin N→ℝ) (i : Fin N) (z : ℝ) :
    let y := oneParamCanonicalScaleMapDot d x
    let P := oneParamSignedLineWordDot h (oneParamCoordinateWordTimesDot (oneParamCanonicalWordPrefixDot b i) y)
    let Q := oneParamSignedLineWordDot h (oneParamCoordinateWordTimesDot (oneParamCanonicalWordSuffixDot b i) y)
    oneParamCanonicalPhysicalWordDot h b d (x+z • Pi.single i (1:ℝ)) =
      (P*oneParamSignedLineFactorDot h (b i,y i+d i*z))*Q := by
  let y := oneParamCanonicalScaleMapDot d x
  let y' := oneParamCanonicalScaleMapDot d (x+z • Pi.single i (1:ℝ))
  have hOther (j : Fin N) (hj : j≠i) : y' j=y j := by
    simp [y',y,oneParamCanonicalScaleMap_apply_dot,Pi.add_apply,Pi.smul_apply,hj]
  have hp : y' i=y i+d i*z := by
    simp [y',y,oneParamCanonicalScaleMap_apply_dot,Pi.add_apply,Pi.smul_apply,mul_comm]
  obtain ⟨_,hPre,hSuf⟩ := oneParamCanonicalWord_split_dot b i
  have hP := oneParamCoordinateWordTimes_unchanged_dot (oneParamCanonicalWordPrefixDot b i) i y' y hPre hOther
  have hQ := oneParamCoordinateWordTimes_unchanged_dot (oneParamCanonicalWordSuffixDot b i) i y' y hSuf hOther
  have he := oneParamCanonicalPhysicalWord_split_dot h b d (x+z • Pi.single i (1:ℝ)) i
  change oneParamCanonicalPhysicalWordDot h b d (x+z • Pi.single i (1:ℝ))=
    (oneParamSignedLineWordDot h (oneParamCoordinateWordTimesDot (oneParamCanonicalWordPrefixDot b i) y')*
      oneParamSignedLineFactorDot h (b i,y' i))*
      oneParamSignedLineWordDot h (oneParamCoordinateWordTimesDot (oneParamCanonicalWordSuffixDot b i) y') at he
  rw [hP,hQ,hp] at he
  exact he

/-- Any fixed physical coordinate word is continuous in its actual
free time variables for a continuous original line. -/
theorem oneParamPhysicalCoordinateWord_continuous_dot {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : ℕ} (h : ℝ→G) (hh : Continuous h) (w : List (Bool×Fin N)) :
    Continuous (fun y : Fin N→ℝ=>oneParamSignedLineWordDot h (oneParamCoordinateWordTimesDot w y)) := by
  induction w with
  | nil =>
    change Continuous (fun _ : Fin N→ℝ=>(1:G))
    exact continuous_const
  | cons a w ih =>
    have hA : Continuous (fun y : Fin N→ℝ=>oneParamSignedLineFactorDot h (a.1,y a.2)) := by
      rcases a with ⟨b,i⟩
      cases b with
      | false => exact (hh.comp (continuous_apply i)).inv
      | true => exact hh.comp (continuous_apply i)
    change Continuous (fun y : Fin N→ℝ=>
      oneParamSignedLineFactorDot h (a.1,y a.2)*
        oneParamSignedLineWordDot h (oneParamCoordinateWordTimesDot w y))
    exact hA.mul ih

theorem oneParamCanonicalPhysicalWord_continuous_dot {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : ℕ} (h : ℝ→G) (hh : Continuous h) (b : Fin N→Bool) (d : Fin N→ℝ) :
    Continuous (oneParamCanonicalPhysicalWordDot h b d) :=
  (oneParamPhysicalCoordinateWord_continuous_dot h hh (oneParamCanonicalWordIndicesDot b)).comp
    (oneParamCanonicalScaleMapDot d).continuous

/-- Actual normalized right-log column of the canonical signed
inner word, including the literal derivative of its scaled
coordinate. The independent bases x_i may range over any points
whose actual scaled time vector lies in the true collar. -/
def oneParamCanonicalNormalizedRightColumnDot {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R U : ℝ→F→L[ℝ]F) (v : ℝ→F) (b : Fin N→Bool) (d x : Fin N→ℝ) (i : Fin N) : F :=
  d i • oneParamCoordinateRightColumnDot R U v (oneParamCanonicalWordPrefixDot b i) (b i) i
    (oneParamCanonicalScaleMapDot d x)

section Actual
open Wigner.SupplementPV
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ))
  (g : ℝ→ℝ→G) {p : ℝ}
  (A : OneParamWordBodyChartDot (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap) p
    (oneParamActualChartCoordinateBracketDot C e))
  (δ u : ℝ) (F : oneParamWordPointFrameDot A δ u) (J : ℕ→ℝ) (T r : ℝ)

/-- True right-logarithmic independent-coordinate derivative of
the actual canonical physical signed inner word. The output is
in the actual tangent space E, exactly through the same held
frame synthesis and fixed ambient inverse coordinate map, for
the full shared insertion derivative of source32. -/
theorem oneParamHeldFrame_actual_canonical_word_rightColumn_dot
    (D : OneParamActualLineHeldFrameDataDot C e g A δ u F J T r)
    {N : ℕ} (b : Fin N→Bool) (d x : Fin N→ℝ)
    (hx : oneParamCanonicalScaleMapDot d x∈oneParamCoordinateWordBoxDot N r)
    (i : Fin N) :
    let h := fun q : ℝ=>g u (δ*q)
    let W := oneParamCanonicalPhysicalWordDot h b d
    let C₀ := oneParamCanonicalNormalizedRightColumnDot D.R (fun q=>Ring.inverse (D.R q))
      (oneParamNormalizedBodyInFrameDot A δ u F) b d x i
    let S := oneParamNormalizedFrameReconstructDot A δ u F
    HasDerivAt (fun z : ℝ=>C.chart (W (x+z • Pi.single i (1:ℝ))*(W x)⁻¹))
      (e.symm (S C₀)) 0 := by
  let h := fun q : ℝ=>g u (δ*q)
  let W := oneParamCanonicalPhysicalWordDot h b d
  let S := oneParamNormalizedFrameReconstructDot A δ u F
  let y := oneParamCanonicalScaleMapDot d x
  let pre := oneParamCanonicalWordPrefixDot b i
  let suf := oneParamCanonicalWordSuffixDot b i
  let P := oneParamSignedLineWordDot h (oneParamCoordinateWordTimesDot pre y)
  let Q := oneParamSignedLineWordDot h (oneParamCoordinateWordTimesDot suf y)
  let a := fun q : ℝ=>oneParamSignedLineFactorDot h (b i,q)
  let t := y i
  let R := D.R
  let U := fun q=>Ring.inverse (R q)
  let v := oneParamNormalizedBodyInFrameDot A δ u F
  let col := oneParamCoordinateRightColumnDot R U v pre (b i) i y
  let C₀ := oneParamCanonicalNormalizedRightColumnDot R U v b d x i
  obtain ⟨_,hV,_,_⟩ := oneParamHeldFrame_actual_signed_word_columns_dot C e g A δ u F J T r D
    (oneParamCoordinateWordTimesDot pre y) (oneParamCoordinateWordTimesDot suf y)
    (oneParamCoordinateWordTimes_mem_dot pre y hx) (oneParamCoordinateWordTimes_mem_dot suf y hx)
    (b i) t (hx i)
  have hBase : HasDerivAt (fun z : ℝ=>e (C.chart (((P*a (t+z))*Q)*((P*a t)*Q)⁻¹))) (S col) 0 := hV
  have hScale : HasDerivAt (fun z : ℝ=>d i*z) (d i) 0 := by
    simpa only [id,mul_one] using (hasDerivAt_id (0:ℝ)).const_mul (d i)
  have hd := hBase.scomp_of_eq 0 hScale (by simp)
  have he : ((fun z : ℝ=>e (C.chart (((P*a (t+z))*Q)*((P*a t)*Q)⁻¹)))∘(fun z=>d i*z)) =
      fun z=>e (C.chart (W (x+z • Pi.single i (1:ℝ))*(W x)⁻¹)) := by
    funext z
    exact congrArg (fun q:G=>e (C.chart q)) (congrArg₂ (fun q w:G=>q*w⁻¹)
      (oneParamCanonicalPhysicalWord_variation_dot h b d x i z).symm
      (oneParamCanonicalPhysicalWord_split_dot h b d x i).symm)
  rw [he] at hd
  have hCol : S C₀=d i • S col := by
    change S (d i • col)=d i • S col
    exact map_smul S _ _
  have hCoord : HasDerivAt (fun z : ℝ=>e (C.chart (W (x+z • Pi.single i (1:ℝ))*(W x)⁻¹))) (S C₀) 0 := by
    rw [hCol]
    exact hd
  have hE := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hCoord
  have hEq : e.symm.toContinuousLinearMap ∘
      (fun z : ℝ=>e (C.chart (W (x+z • Pi.single i (1:ℝ))*(W x)⁻¹))) =
      fun z=>C.chart (W (x+z • Pi.single i (1:ℝ))*(W x)⁻¹) := by
    funext z
    exact e.symm_apply_apply _
  rw [hEq] at hE
  exact hE

end Actual

#check oneParamCanonicalWordIndicesDot
#print axioms oneParamCanonicalWordIndicesDot
#check oneParamCanonicalWordPrefixDot
#print axioms oneParamCanonicalWordPrefixDot
#check oneParamCanonicalWordSuffixDot
#print axioms oneParamCanonicalWordSuffixDot
#check oneParamCanonicalWord_split_dot
#print axioms oneParamCanonicalWord_split_dot
#check oneParamCoordinateWordTimes_unchanged_dot
#print axioms oneParamCoordinateWordTimes_unchanged_dot
#check oneParamCanonicalScaleMapDot
#print axioms oneParamCanonicalScaleMapDot
#check oneParamCanonicalScaleMap_apply_dot
#print axioms oneParamCanonicalScaleMap_apply_dot
#check oneParamCanonicalScaleMap_norm_le_one_dot
#print axioms oneParamCanonicalScaleMap_norm_le_one_dot
#check oneParamCanonicalPhysicalWordDot
#print axioms oneParamCanonicalPhysicalWordDot
#check oneParamCanonicalPhysicalWord_split_dot
#print axioms oneParamCanonicalPhysicalWord_split_dot
#check oneParamCanonicalPhysicalWord_variation_dot
#print axioms oneParamCanonicalPhysicalWord_variation_dot
#check oneParamPhysicalCoordinateWord_continuous_dot
#print axioms oneParamPhysicalCoordinateWord_continuous_dot
#check oneParamCanonicalPhysicalWord_continuous_dot
#print axioms oneParamCanonicalPhysicalWord_continuous_dot
#check oneParamCanonicalNormalizedRightColumnDot
#print axioms oneParamCanonicalNormalizedRightColumnDot
#check oneParamHeldFrame_actual_canonical_word_rightColumn_dot
#print axioms oneParamHeldFrame_actual_canonical_word_rightColumn_dot

end Wigner.Supplement51.Parametric
