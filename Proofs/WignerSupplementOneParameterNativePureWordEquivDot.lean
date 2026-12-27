module
public import WignerSupplementOneParameterActualSelectedPureWordCoordinateDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology ContDiff

/-- Forget the native axis label. This auxiliary recursion only
has a genuine inverse claim on the exact second-degree-zero
subtype below; no second-axis word is identified with a first-axis
word in any evaluation theorem. -/
def oneParamForgetNativePureWordDot : PureBigradedBracketWordDot→OneParamBracketWordDot :=
  PureBigradedBracketWordDot.rec OneParamBracketWordDot.leaf OneParamBracketWordDot.leaf
    (fun _ _ l r=>OneParamBracketWordDot.bracket l r)

theorem oneParamForgetNativePureWord_left_inverse_dot (w : OneParamBracketWordDot) :
    oneParamForgetNativePureWordDot (oneParamIntrinsicPureWordDot w)=w := by
  induction w with
  | leaf j => rfl
  | bracket l r hl hr =>
    change OneParamBracketWordDot.bracket
      (oneParamForgetNativePureWordDot (oneParamIntrinsicPureWordDot l))
      (oneParamForgetNativePureWordDot (oneParamIntrinsicPureWordDot r))=
        OneParamBracketWordDot.bracket l r
    rw [hl,hr]

/-- A native word has second degree zero exactly when it is a
literal original first-axis word. Its ordered bracket tree and
all leaf indices are unchanged. -/
theorem oneParamForgetNativePureWord_right_inverse_dot
    (w : PureBigradedBracketWordDot) (h : (pureWordDegreeDot w).2=0) :
    oneParamIntrinsicPureWordDot (oneParamForgetNativePureWordDot w)=w := by
  induction w with
  | first j => rfl
  | second j =>
    change j+1=0 at h
    omega
  | bracket l r hl hr =>
    change (pureWordDegreeDot l).2+(pureWordDegreeDot r).2=0 at h
    have h₁ : (pureWordDegreeDot l).2=0 := by omega
    have h₂ : (pureWordDegreeDot r).2=0 := by omega
    change PureBigradedBracketWordDot.bracket
      (oneParamIntrinsicPureWordDot (oneParamForgetNativePureWordDot l))
      (oneParamIntrinsicPureWordDot (oneParamForgetNativePureWordDot r))=
        PureBigradedBracketWordDot.bracket l r
    rw [hl h₁,hr h₂]

/-- Literal equivalence between original one-axis bracket trees
and native pure bidegree words with second degree zero. This
transports selected finite sets bijectively without choosing a
new generating family or making a rank assumption. -/
def oneParamFirstAxisNativeWordEquivDot :
    OneParamBracketWordDot≃{w : PureBigradedBracketWordDot // (pureWordDegreeDot w).2=0} where
  toFun w := ⟨oneParamIntrinsicPureWordDot w,by rw [oneParamIntrinsicPureWord_degree_dot]⟩
  invFun w := oneParamForgetNativePureWordDot w.val
  left_inv := oneParamForgetNativePureWord_left_inverse_dot
  right_inv w := Subtype.ext (oneParamForgetNativePureWord_right_inverse_dot w.val w.property)

theorem oneParamFirstAxisNativeWordEquiv_degree_dot
    (w : {w : PureBigradedBracketWordDot // (pureWordDegreeDot w).2=0}) :
    oneParamBracketWordDegreeDot (oneParamFirstAxisNativeWordEquivDot.symm w)=
      (pureWordDegreeDot w.val).1 := by
  have h := oneParamIntrinsicPureWord_degree_dot (oneParamForgetNativePureWordDot w.val)
  rw [oneParamForgetNativePureWord_right_inverse_dot w.val w.property] at h
  exact (congrArg Prod.fst h).symm

theorem oneParamForgetNativePureWord_bracket_dot (l r : PureBigradedBracketWordDot) :
    oneParamForgetNativePureWordDot (.bracket l r)=
      .bracket (oneParamForgetNativePureWordDot l) (oneParamForgetNativePureWordDot r) :=
  rfl

theorem oneParamFirstAxisNativeWordEquiv_bracket_dot
    (l r : {w : PureBigradedBracketWordDot // (pureWordDegreeDot w).2=0}) :
    oneParamFirstAxisNativeWordEquivDot.symm
      (⟨.bracket l.val r.val,by
        change (pureWordDegreeDot l.val).2+(pureWordDegreeDot r.val).2=0
        rw [l.property,r.property,add_zero]⟩)=
      .bracket (oneParamFirstAxisNativeWordEquivDot.symm l)
        (oneParamFirstAxisNativeWordEquivDot.symm r) :=
  rfl

/-- Preserve the exact ordinary original leaf evaluations and
continuous bilinear bracket, with arbitrary second-axis data
which is never used by a first-axis original word. -/
theorem oneParamIntrinsicPureWord_eval_dot {m : ℕ}
    (f : ℝ→ℝ→Fin m→ℝ)
    (B : (Fin m→ℝ)→L[ℝ](Fin m→ℝ)→L[ℝ](Fin m→ℝ))
    (p : ℝ) (L Y : ℕ→Fin m→ℝ)
    (hL : ∀ j,L (j+1)=oneParamLineTaylorLeafDot f j p)
    (w : OneParamBracketWordDot) :
    pureWordEvalDot (forgetContinuousBracketDot B) L Y (oneParamIntrinsicPureWordDot w)=
      oneParamLineBracketWordDot f B w p := by
  induction w with
  | leaf j => exact hL j
  | bracket l r hl hr =>
    change B (pureWordEvalDot (forgetContinuousBracketDot B) L Y (oneParamIntrinsicPureWordDot l))
      (pureWordEvalDot (forgetContinuousBracketDot B) L Y (oneParamIntrinsicPureWordDot r))=
      B (oneParamLineBracketWordDot f B l p) (oneParamLineBracketWordDot f B r p)
    rw [hl,hr]

/-- The inverse equivalence preserves the genuine vector ordinary
Taylor coefficients of any actual fixed parameter slice. The
native first-axis leaf reads L(j+1), so L(n) is the ordinary
body coefficient n-1. The old leaf uses the same coordinatewise
ordinary coefficient by the exact continuous linear projection
identity, not a formal or rescaled replacement. -/
theorem oneParamFrozenOriginalPureWord_eval_dot {X : Type*} {m : ℕ}
    (F : X→ℝ→Fin m→ℝ) (u : X) (hF : ContDiffAt ℝ ∞ (F u) 0)
    (B : (Fin m→ℝ)→L[ℝ](Fin m→ℝ)→L[ℝ](Fin m→ℝ))
    (Y : ℕ→Fin m→ℝ) (w : {w : PureBigradedBracketWordDot // (pureWordDegreeDot w).2=0}) :
    pureWordEvalDot (forgetContinuousBracketDot B)
      (fun n=>ordinaryTaylorCoeffDot (F u) (n-1)) Y w.val=
      oneParamLineBracketWordDot (fun t _=>F u t) B
        (oneParamFirstAxisNativeWordEquivDot.symm w) 0 := by
  let f : ℝ→ℝ→Fin m→ℝ := fun t _=>F u t
  let L := fun n : ℕ=>ordinaryTaylorCoeffDot (F u) (n-1)
  have hLeaf (j : ℕ) : L (j+1)=oneParamLineTaylorLeafDot f j 0 := by
    funext k
    let P : (Fin m→ℝ)→L[ℝ]ℝ := ContinuousLinearMap.proj k
    have h := ordinaryTaylorCoeff_clm_comp_dot P (F u) j hF
    change (ordinaryTaylorCoeffDot (F u) (j+1-1)) k=
      ordinaryTaylorCoeffDot (fun t=>F u t k) j
    simpa only [Nat.add_sub_cancel] using! h.symm
  calc
    _=pureWordEvalDot (forgetContinuousBracketDot B) L Y
        (oneParamIntrinsicPureWordDot (oneParamForgetNativePureWordDot w.val)) :=
      congrArg (pureWordEvalDot (forgetContinuousBracketDot B) L Y)
        (oneParamForgetNativePureWord_right_inverse_dot w.val w.property).symm
    _=_ := oneParamIntrinsicPureWord_eval_dot f B 0 L Y hLeaf (oneParamForgetNativePureWordDot w.val)

#check oneParamForgetNativePureWordDot
#print axioms oneParamForgetNativePureWordDot
#check oneParamForgetNativePureWord_left_inverse_dot
#print axioms oneParamForgetNativePureWord_left_inverse_dot
#check oneParamForgetNativePureWord_right_inverse_dot
#print axioms oneParamForgetNativePureWord_right_inverse_dot
#check oneParamFirstAxisNativeWordEquivDot
#print axioms oneParamFirstAxisNativeWordEquivDot
#check oneParamFirstAxisNativeWordEquiv_degree_dot
#print axioms oneParamFirstAxisNativeWordEquiv_degree_dot
#check oneParamForgetNativePureWord_bracket_dot
#print axioms oneParamForgetNativePureWord_bracket_dot
#check oneParamFirstAxisNativeWordEquiv_bracket_dot
#print axioms oneParamFirstAxisNativeWordEquiv_bracket_dot
#check oneParamIntrinsicPureWord_eval_dot
#print axioms oneParamIntrinsicPureWord_eval_dot
#check oneParamFrozenOriginalPureWord_eval_dot
#print axioms oneParamFrozenOriginalPureWord_eval_dot

end Wigner.Supplement51.Parametric
