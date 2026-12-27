module
public import WignerSupplementOneParameterFrozenActualAllWordGenerationDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Wigner.SupplementPV Wigner.SupplementPV.AnalyticGerms
  Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology BigOperators ContDiff

/-- The literal original selected finite pure-word set, relabeled
bijectively by exactly the old original bracket trees. -/
def oneParamFrozenSelectedWordsDot (S : Finset PaperMultiLinePureWordDot) :
    Finset OneParamBracketWordDot :=
  S.map oneParamFirstAxisNativeWordEquivDot.symm.toEmbedding

def oneParamFrozenSelectedWordEquivDot (S : Finset PaperMultiLinePureWordDot) :
    (oneParamFrozenSelectedWordsDot S)≃S where
  toFun k := ⟨oneParamFirstAxisNativeWordEquivDot k.1,by
    obtain ⟨w,hw,he⟩ := Finset.mem_map.mp k.2
    change oneParamFirstAxisNativeWordEquivDot.symm w=k.1 at he
    rw [←he,Equiv.apply_symm_apply]
    exact hw⟩
  invFun k := ⟨oneParamFirstAxisNativeWordEquivDot.symm k.1,
    Finset.mem_map.mpr ⟨k.1,k.2,rfl⟩⟩
  left_inv k := Subtype.ext (oneParamFirstAxisNativeWordEquivDot.symm_apply_apply k.1)
  right_inv k := Subtype.ext (oneParamFirstAxisNativeWordEquivDot.apply_symm_apply k.1)

theorem oneParamFrozenSelectedWordEquiv_degree_dot
    (S : Finset PaperMultiLinePureWordDot) (k : oneParamFrozenSelectedWordsDot S) :
    oneParamBracketWordDegreeDot k.1=
      paperMultiLineWordWeightDot (oneParamFrozenSelectedWordEquivDot S k).1 := by
  have h := oneParamFirstAxisNativeWordEquiv_degree_dot (oneParamFirstAxisNativeWordEquivDot k.1)
  rw [Equiv.symm_apply_apply] at h
  exact h

theorem oneParamFrozenSelectedWordEquiv_card_dot (S : Finset PaperMultiLinePureWordDot) :
    Fintype.card (oneParamFrozenSelectedWordsDot S)=S.card := by
  rw [Fintype.card_congr (oneParamFrozenSelectedWordEquivDot S),Fintype.card_coe]

section ActualFixed
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}
  {B : (Fin m→ℝ)→L[ℝ](Fin m→ℝ)→L[ℝ](Fin m→ℝ)}
  {F : X→ℝ→Fin m→ℝ} {p : X}
  (D : PaperMultiLineLocalAnalyticDataDot B F p) (u : X)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- The dummy real parameter is genuinely absent from ALL original
word evaluations, not only the finite selected set. -/
theorem oneParamFrozenOldWord_dummy_constant_dot (w : OneParamBracketWordDot) (x : ℝ) :
    oneParamLineBracketWordDot (fun t _=>F u t) B w x=
      oneParamLineBracketWordDot (fun t _=>F u t) B w 0 := by
  induction w with
  | leaf j => rfl
  | bracket l r hl hr =>
    change B (oneParamLineBracketWordDot (fun t _=>F u t) B l x)
      (oneParamLineBracketWordDot (fun t _=>F u t) B r x)=
      B (oneParamLineBracketWordDot (fun t _=>F u t) B l 0)
        (oneParamLineBracketWordDot (fun t _=>F u t) B r 0)
    rw [hl,hr]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem oneParamFrozenOldWord_native_eval_dot (hF : ContDiffAt ℝ ∞ (F u) 0)
    (w : OneParamBracketWordDot) (x : ℝ) :
    oneParamLineBracketWordDot (fun t _=>F u t) B w x=
      paperMultiLinePureWordEvalDot B F (oneParamFirstAxisNativeWordEquivDot w) u := by
  rw [oneParamFrozenOldWord_dummy_constant_dot (B:=B) (F:=F) u w x]
  have h := oneParamFrozenOriginalPureWord_eval_dot F u hF B (fun _=>0)
    (oneParamFirstAxisNativeWordEquivDot w)
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

/-- Actual frozen finite bracket table, with the selected literal
original words exactly relabeled. Every original spare local
generation field is supplied by the proved true pointwise
generation, with scalar coefficients constant in the dummy
parameter. No simultaneous collar for infinitely many original
parameter-dependent germs is asserted or used. -/
def oneParamFrozenActualBracketTableDot (hu : u∈Metric.closedBall p D.radius)
    (hF : ContDiffAt ℝ ∞ (F u) 0) :
    OneParamBracketTableDot 0
      (oneParamLineBracketWordDot (fun t _=>F u t) B)
      oneParamBracketWordDegreeDot OneParamBracketWordDot.bracket := by
  classical
  let S := D.degreeData.selected
  let T := oneParamFrozenSelectedWordsDot S
  let q := oneParamFrozenSelectedWordEquivDot S
  let v := oneParamLineBracketWordDot (fun t _=>F u t) B
  let d := oneParamBracketWordDegreeDot
  let c (i j k : T) (_ : ℝ) := paperMultiLineBracketCoeffDot D (q i) (q j) (q k) u
  have hV (w : OneParamBracketWordDot) (x : ℝ) :
      v w x=paperMultiLinePureWordEvalDot B F (oneParamFirstAxisNativeWordEquivDot w) u :=
    oneParamFrozenOldWord_native_eval_dot (B:=B) (F:=F) u hF w x
  have hd (k : T) : d k.1=paperMultiLineWordWeightDot (q k).1 :=
    oneParamFrozenSelectedWordEquiv_degree_dot S k
  refine {
    indices:=T
    local_generates:=?_
    coeff:=c
    radius:=D.radius
    radius_pos:=D.positive
    vector_analytic:=?_
    coeff_analytic:=?_
    zero_above:=?_
    identity:=?_ }
  · intro w
    obtain ⟨b,hb,hEq⟩ := oneParamFrozenActualWord_selected_dot D u hu w
    let U := T.filter (fun k=>d k≤d w)
    have hUT : U⊆T := Finset.filter_subset _ _
    let a (k : OneParamBracketWordDot) : ℝ :=
      if hk : k∈T then b (q ⟨k,hk⟩) else 0
    have ha (k : T) : a k.1=b (q k) := by simp [a,k.2]
    refine ⟨U,(fun k hk=>Finset.mem_filter.mp hk),fun k _=>a k.1,?_,?_⟩
    · intro k
      exact analyticAt_const
    · apply Filter.Eventually.of_forall
      intro x l
      calc
        (∑ k : U,a k.1*v k.1 x l)=∑ k∈U,a k*v k x l :=
          Finset.sum_coe_sort U (fun k=>a k*v k x l)
        _=∑ k∈T,a k*v k x l := by
          apply Finset.sum_subset hUT
          intro k hk hku
          have hlt : d w<d k:=lt_of_not_ge (fun h=>hku (Finset.mem_filter.mpr ⟨hk,h⟩))
          have hz : b (q ⟨k,hk⟩)=0 := hb _ (by rw [←hd ⟨k,hk⟩]; exact hlt)
          rw [ha ⟨k,hk⟩,hz,zero_mul]
        _=∑ k : T,a k.1*v k.1 x l :=
          (Finset.sum_coe_sort T (fun k=>a k*v k x l)).symm
        _=∑ k : T,b (q k)*paperMultiLinePureWordEvalDot B F (q k).1 u l := by
          apply Finset.sum_congr rfl
          intro k _
          rw [ha k,hV k.1 x]; rfl
        _=∑ k : PaperMultiLineSelectedWordDot D,b k*paperMultiLinePureWordEvalDot B F k.1 u l :=
          q.sum_comp (fun k=>b k*paperMultiLinePureWordEvalDot B F k.1 u l)
        _=v w x l := by
          rw [hV w x,hEq]
          simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  · intro i l x hx
    have he : (fun y=>v i.1 y l)=(fun _ : ℝ=>v i.1 0 l) := by
      funext y
      exact congrFun (oneParamFrozenOldWord_dummy_constant_dot (B:=B) (F:=F) u i.1 y) l
    rw [he]
    exact analyticAt_const
  · intro i j k x hx
    exact analyticAt_const
  · intro i j k hk
    funext x
    apply paperMultiLineRepresentationCoeff_guard_dot D _ _ _
    rw [paperMultiLineWordWeight_bracket_dot,←hd i,←hd j,←hd k]
    exact not_le_of_gt hk
  · intro i j x hx l
    have h := paperMultiLineRepresentationCoeff_exact_dot D
      (paperMultiLinePureBracketDot (q i).1 (q j).1)
      (paperMultiLineFiniteRequests_bracket_dot _ _ (q i) (q j)) u hu
    have h' : paperMultiLinePureWordEvalDot B F
        (paperMultiLinePureBracketDot (q i).1 (q j).1) u l=
        ∑ k : PaperMultiLineSelectedWordDot D,
          paperMultiLineBracketCoeffDot D (q i) (q j) k u*
            paperMultiLinePureWordEvalDot B F k.1 u l := by
      have he := congrFun h l
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using! he
    calc
      (∑ k : T,c i j k x*v k.1 x l)=
          ∑ k : T,paperMultiLineBracketCoeffDot D (q i) (q j) (q k) u*
            paperMultiLinePureWordEvalDot B F (q k).1 u l := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hV k.1 x]; rfl
      _=∑ k : PaperMultiLineSelectedWordDot D,
          paperMultiLineBracketCoeffDot D (q i) (q j) k u*
            paperMultiLinePureWordEvalDot B F k.1 u l :=
        q.sum_comp (fun k => paperMultiLineBracketCoeffDot D (q i) (q j) k u * paperMultiLinePureWordEvalDot B F k.1 u l)
      _=v (OneParamBracketWordDot.bracket i.1 j.1) x l := by
        rw [←h',hV _ x]; rfl

theorem oneParamFrozenActualBracketTable_indices_dot
    (hu : u∈Metric.closedBall p D.radius) (hF : ContDiffAt ℝ ∞ (F u) 0) :
    (oneParamFrozenActualBracketTableDot D u hu hF).indices=
      oneParamFrozenSelectedWordsDot D.degreeData.selected := rfl

theorem oneParamFrozenActualBracketTable_radius_dot
    (hu : u∈Metric.closedBall p D.radius) (hF : ContDiffAt ℝ ∞ (F u) 0) :
    (oneParamFrozenActualBracketTableDot D u hu hF).radius=D.radius := rfl

theorem oneParamFrozenActualBracketTable_coeff_dot
    (hu : u∈Metric.closedBall p D.radius) (hF : ContDiffAt ℝ ∞ (F u) 0)
    (i j k : (oneParamFrozenActualBracketTableDot D u hu hF).indices) (x : ℝ) :
    (oneParamFrozenActualBracketTableDot D u hu hF).coeff i j k x=
      paperMultiLineBracketCoeffDot D
        (oneParamFrozenSelectedWordEquivDot D.degreeData.selected i)
        (oneParamFrozenSelectedWordEquivDot D.degreeData.selected j)
        (oneParamFrozenSelectedWordEquivDot D.degreeData.selected k) u := rfl

end ActualFixed

#check oneParamFrozenSelectedWordsDot
#print axioms oneParamFrozenSelectedWordsDot
#check oneParamFrozenSelectedWordEquivDot
#print axioms oneParamFrozenSelectedWordEquivDot
#check oneParamFrozenSelectedWordEquiv_degree_dot
#print axioms oneParamFrozenSelectedWordEquiv_degree_dot
#check oneParamFrozenSelectedWordEquiv_card_dot
#print axioms oneParamFrozenSelectedWordEquiv_card_dot
#check oneParamFrozenOldWord_dummy_constant_dot
#print axioms oneParamFrozenOldWord_dummy_constant_dot
#check oneParamFrozenOldWord_native_eval_dot
#print axioms oneParamFrozenOldWord_native_eval_dot
#check oneParamFrozenActualBracketTableDot
#print axioms oneParamFrozenActualBracketTableDot
#check oneParamFrozenActualBracketTable_indices_dot
#print axioms oneParamFrozenActualBracketTable_indices_dot
#check oneParamFrozenActualBracketTable_radius_dot
#print axioms oneParamFrozenActualBracketTable_radius_dot
#check oneParamFrozenActualBracketTable_coeff_dot
#print axioms oneParamFrozenActualBracketTable_coeff_dot

end Wigner.Supplement51.Parametric
