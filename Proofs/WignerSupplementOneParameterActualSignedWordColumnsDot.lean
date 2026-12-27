module
public import WignerSupplementOneParameterActualGroupIncrementCalculusDot
public import WignerSupplementOneParameterActualNormalizedAdjointInverseDot
public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.Group

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Wigner.SupplementPV
open scoped Topology Ring

/-- A signed physical line factor. True means the line itself;
false means the literal inverse group element. -/
def oneParamSignedLineFactorDot {G : Type*} [Group G] (g : ℝ→G) (a : Bool×ℝ) : G :=
  if a.1 then g a.2 else (g a.2)⁻¹

/-- Actual ordered word, with no commutation or formal Lie product. -/
def oneParamSignedLineWordDot {G : Type*} [Group G] (g : ℝ→G) (w : List (Bool×ℝ)) : G :=
  w.foldr (fun a b=>oneParamSignedLineFactorDot g a*b) 1

def oneParamSignedWordInverseDot (w : List (Bool×ℝ)) : List (Bool×ℝ) :=
  w.reverse.map (fun a=>(!a.1,a.2))

theorem oneParamSignedLineWord_append_dot {G : Type*} [Group G] (g : ℝ→G)
    (u v : List (Bool×ℝ)) :
    oneParamSignedLineWordDot g (u++v) =
      oneParamSignedLineWordDot g u*oneParamSignedLineWordDot g v := by
  induction u with
  | nil => simp [oneParamSignedLineWordDot]
  | cons a u ih =>
    change oneParamSignedLineFactorDot g a*oneParamSignedLineWordDot g (u++v)=
      (oneParamSignedLineFactorDot g a*oneParamSignedLineWordDot g u)*oneParamSignedLineWordDot g v
    rw [ih,mul_assoc]

theorem oneParamSignedLineFactor_flip_dot {G : Type*} [Group G] (g : ℝ→G) (a : Bool×ℝ) :
    oneParamSignedLineFactorDot g (!a.1,a.2)=(oneParamSignedLineFactorDot g a)⁻¹ := by
  rcases a with ⟨b,t⟩
  cases b <;> simp [oneParamSignedLineFactorDot]

theorem oneParamSignedLineWord_inverse_dot {G : Type*} [Group G] (g : ℝ→G)
    (w : List (Bool×ℝ)) :
    oneParamSignedLineWordDot g (oneParamSignedWordInverseDot w)=(oneParamSignedLineWordDot g w)⁻¹ := by
  induction w with
  | nil => simp [oneParamSignedWordInverseDot,oneParamSignedLineWordDot]
  | cons a w ih =>
    have h : oneParamSignedWordInverseDot (a::w)=oneParamSignedWordInverseDot w++[(!a.1,a.2)] := by
      simp [oneParamSignedWordInverseDot]
    rw [h,oneParamSignedLineWord_append_dot,ih]
    change (oneParamSignedLineWordDot g w)⁻¹*
        (oneParamSignedLineFactorDot g (!a.1,a.2)*1) =
      (oneParamSignedLineFactorDot g a*oneParamSignedLineWordDot g w)⁻¹
    rw [mul_one,oneParamSignedLineFactor_flip_dot,mul_inv_rev]

theorem oneParamSignedWordInverse_length_dot (w : List (Bool×ℝ)) :
    (oneParamSignedWordInverseDot w).length=w.length := by simp [oneParamSignedWordInverseDot]

theorem oneParamSignedWordInverse_times_dot (w : List (Bool×ℝ)) (s : Set ℝ)
    (h : ∀ a∈w,a.2∈s) : ∀ a∈oneParamSignedWordInverseDot w,a.2∈s := by
  intro a ha
  obtain ⟨b,hb,hab⟩ := List.mem_map.mp ha
  rw [←hab]
  exact h b (List.mem_reverse.mp hb)

/-- Selected normalized operators for the positive and inverse
physical line factors, in the same fixed generated frame. -/
def oneParamSignedOperatorFactorDot {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R U : ℝ→F→L[ℝ]F) (a : Bool×ℝ) : F→L[ℝ]F :=
  if a.1 then R a.2 else U a.2

def oneParamSignedOperatorWordDot {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R U : ℝ→F→L[ℝ]F) (w : List (Bool×ℝ)) : F→L[ℝ]F :=
  w.foldr (fun a B=>(oneParamSignedOperatorFactorDot R U a).comp B) (ContinuousLinearMap.id ℝ F)

section AdjointWords
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)
  {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ))
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual coordinate Ad intertwiner acts on every actual
synthesized tangent vector, without an inverse to synthesis. -/
theorem oneParamActualCoordinateAd_reconstruct_vector_dot
    (a : G) (S : F→L[ℝ](Fin m→ℝ)) (A : F→L[ℝ]F)
    (hA : (oneParamActualCoordinateAdDot C e a).comp S=S.comp A)
    (w : E) (v : F) (hv : e w=S v) :
    e (oneParamActualGroupAdDot C a w)=S (A v) := by
  have h : oneParamActualCoordinateAdDot C e a (S v)=S (A v) := DFunLike.congr_fun hA v
  rw [←hv,oneParamActualCoordinateAd_apply_dot,e.symm_apply_apply] at h
  exact h

theorem oneParamActualGroupConjugation_one_differentiable_dot :
    DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (1:G)) 0 := by
  obtain ⟨ht,_⟩ := paper_chart_identity C
  have he : oneParamActualGroupConjugationDot C (1:G)=ᶠ[𝓝 (0:E)] id := by
    filter_upwards [C.chart.open_target.mem_nhds ht] with y hy
    simp [oneParamActualGroupConjugationDot,C.chart.right_inv hy]
  exact ((hasFDerivAt_id (𝕜:=ℝ) (0:E)).congr_of_eventuallyEq he).differentiableAt

/-- For any finite actual signed line word the ordered product of
the true normalized adjoints reconstructs its physical adjoint on
the same frame. The product itself has genuine differentiable
conjugation at identity by induction using the exact group law.
A uniform size cap depends only on the number of physical factors. -/
theorem oneParamActualSignedWord_adjoint_reconstruct_dot
    (g : ℝ→G) (S : F→L[ℝ](Fin m→ℝ)) (R U : ℝ→F→L[ℝ]F) (T : Set ℝ)
    (hConj : ∀ t∈T,DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (g t)) 0 ∧
      DifferentiableAt ℝ (oneParamActualGroupConjugationDot C ((g t)⁻¹)) 0)
    (hAd : ∀ t∈T,(oneParamActualCoordinateAdDot C e (g t)).comp S=S.comp (R t) ∧
      (oneParamActualCoordinateAdDot C e ((g t)⁻¹)).comp S=S.comp (U t))
    (hNorm : ∀ t∈T,‖R t‖≤2 ∧ ‖U t‖≤2)
    (w : List (Bool×ℝ)) (hTimes : ∀ a∈w,a.2∈T) :
    DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (oneParamSignedLineWordDot g w)) 0 ∧
    (oneParamActualCoordinateAdDot C e (oneParamSignedLineWordDot g w)).comp S =
      S.comp (oneParamSignedOperatorWordDot R U w) ∧
    ‖oneParamSignedOperatorWordDot R U w‖ ≤ (2:ℝ)^w.length := by
  induction w with
  | nil =>
    change DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (1:G)) 0 ∧
      (oneParamActualCoordinateAdDot C e (1:G)).comp S=S.comp (ContinuousLinearMap.id ℝ F) ∧
      ‖ContinuousLinearMap.id ℝ F‖≤(2:ℝ)^0
    refine ⟨oneParamActualGroupConjugation_one_differentiable_dot C,?_,?_⟩
    · simp only [oneParamActualCoordinateAd_one_dot,ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id]
    · simpa only [pow_zero] using (ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=F))
  | cons a w ih =>
    let aG := oneParamSignedLineFactorDot g a
    let aR := oneParamSignedOperatorFactorDot R U a
    let wG := oneParamSignedLineWordDot g w
    let wR := oneParamSignedOperatorWordDot R U w
    have ht := hTimes a (List.mem_cons_self)
    have hFactor : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C aG) 0 ∧
        (oneParamActualCoordinateAdDot C e aG).comp S=S.comp aR ∧ ‖aR‖≤2 := by
      rcases a with ⟨b,t⟩
      cases b with
      | false => exact ⟨(hConj t ht).2,(hAd t ht).2,(hNorm t ht).2⟩
      | true => exact ⟨(hConj t ht).1,(hAd t ht).1,(hNorm t ht).1⟩
    obtain ⟨hFa,hRA,hNA⟩ := hFactor
    obtain ⟨hFw,hRW,hNW⟩ := ih (fun b hb=>hTimes b (List.mem_cons_of_mem a hb))
    change DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (aG*wG)) 0 ∧
      (oneParamActualCoordinateAdDot C e (aG*wG)).comp S=S.comp (aR.comp wR) ∧
      ‖aR.comp wR‖≤(2:ℝ)^(w.length+1)
    refine ⟨(oneParamActualGroupConjugation_mul_hasFDerivAt_dot C hFa hFw).differentiableAt,?_,?_⟩
    · rw [oneParamActualCoordinateAd_mul_dot C e hFa hFw]
      apply ContinuousLinearMap.ext
      intro v
      have hW : oneParamActualCoordinateAdDot C e wG (S v)=S (wR v) := DFunLike.congr_fun hRW v
      have hA : oneParamActualCoordinateAdDot C e aG (S (wR v))=S (aR (wR v)) :=
        DFunLike.congr_fun hRA (wR v)
      change oneParamActualCoordinateAdDot C e aG (oneParamActualCoordinateAdDot C e wG (S v))=
        S (aR (wR v))
      rw [hW,hA]
    · calc
        _≤‖aR‖*‖wR‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _≤2*(2:ℝ)^w.length := mul_le_mul hNA hNW (norm_nonneg _) (by norm_num)
        _=_ := by rw [pow_succ,mul_comm]

end AdjointWords

section ActualVarying
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

/-- Exactly one true group factor varies in an otherwise fixed
ordered product. The left increment is conjugated by the inverse
suffix, the right increment by the prefix and current factor.
Both formulas are group identities followed by the true
coordinate derivative, not formal logarithmic columns. -/
theorem oneParamActualWordVariable_increments_hasDerivAt_dot
    (P Q : G) (a : ℝ→G) (t : ℝ) (w : E)
    (ha : ContinuousAt a t)
    (hP : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C P) 0)
    (hQi : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C Q⁻¹) 0)
    (hAt : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (a t)) 0)
    (hA : HasDerivAt (fun s : ℝ=>C.chart ((a t)⁻¹*a (t+s))) w 0) :
    HasDerivAt (fun s : ℝ=>C.chart (((P*a t)*Q)⁻¹*((P*a (t+s))*Q)))
      (oneParamActualGroupAdDot C Q⁻¹ w) 0 ∧
    HasDerivAt (fun s : ℝ=>C.chart (((P*a (t+s))*Q)*((P*a t)*Q)⁻¹))
      (oneParamActualGroupAdDot C P (oneParamActualGroupAdDot C (a t) w)) 0 := by
  let H := fun s : ℝ=>(a t)⁻¹*a (t+s)
  let V := fun s : ℝ=>a (t+s)*(a t)⁻¹
  have hs : ContinuousAt (fun s : ℝ=>t+s) 0 := continuousAt_const.add continuousAt_id
  have hAt' : ContinuousAt a (t+0) := by simpa only [add_zero] using ha
  have hH₀ : H 0=1 := by simp [H]
  have hV₀ : V 0=1 := by simp [V]
  have hHc : ContinuousAt H 0 := continuousAt_const.mul (hAt'.comp hs)
  have hVc : ContinuousAt V 0 := (hAt'.comp hs).mul continuousAt_const
  have hL := oneParamActualConjugatedIncrement_hasDerivAt_dot C Q⁻¹ H w hQi hH₀ hHc hA
  have hL' : HasDerivAt (fun s=>C.chart ((Q⁻¹*H s)*Q)) (oneParamActualGroupAdDot C Q⁻¹ w) 0 := by
    simpa only [inv_inv] using hL
  have hRight := oneParamActualRightIncrement_hasDerivAt_dot C a t w ha hAt hA
  have hR := oneParamActualConjugatedIncrement_hasDerivAt_dot C P V
    (oneParamActualGroupAdDot C (a t) w) hP hV₀ hVc hRight
  have hEqL : (fun s : ℝ=>C.chart ((Q⁻¹*H s)*Q)) =
      fun s=>C.chart (((P*a t)*Q)⁻¹*((P*a (t+s))*Q)) := by
    funext s
    congr 1
    dsimp only [H]
    group
  have hEqR : (fun s : ℝ=>C.chart ((P*V s)*P⁻¹)) =
      fun s=>C.chart (((P*a (t+s))*Q)*((P*a t)*Q)⁻¹) := by
    funext s
    congr 1
    dsimp only [V]
    group
  rw [hEqL] at hL'
  rw [hEqR] at hR
  exact ⟨hL',hR⟩

end ActualVarying

section Columns
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ))
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Actual left and right independent-coordinate columns of any
finite signed physical line word. A single chosen factor moves
at the actual time t, with all prefix/suffix factor times held
fixed. Both signs and the exact ordered inverse suffix are kept.
The original normalized body v and the true reconstructed
adjoints give the actual Fréchet-directional columns after the
fixed ambient coordinate change. Norm bounds are on normalized
columns only and have no ambient frame condition number. -/
theorem oneParamActualSignedLineWord_columns_dot
    (g : ℝ→G) (S : F→L[ℝ](Fin m→ℝ)) (R U : ℝ→F→L[ℝ]F) (T : Set ℝ)
    (hConj : ∀ t∈T,DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (g t)) 0 ∧
      DifferentiableAt ℝ (oneParamActualGroupConjugationDot C ((g t)⁻¹)) 0)
    (hAd : ∀ t∈T,(oneParamActualCoordinateAdDot C e (g t)).comp S=S.comp (R t) ∧
      (oneParamActualCoordinateAdDot C e ((g t)⁻¹)).comp S=S.comp (U t))
    (hNorm : ∀ t∈T,‖R t‖≤2 ∧ ‖U t‖≤2)
    (pre suf : List (Bool×ℝ))
    (hPrefix : ∀ a∈pre,a.2∈T) (hSuffix : ∀ a∈suf,a.2∈T)
    (b : Bool) (t : ℝ) (ht : t∈T) (hCont : ContinuousAt g t)
    (w : E) (v : F) (hv : e w=S v)
    (hBody : HasDerivAt (fun s : ℝ=>C.chart ((g t)⁻¹*g (t+s))) w 0) :
    let P := oneParamSignedLineWordDot g pre
    let Q := oneParamSignedLineWordDot g suf
    let a := fun x : ℝ=>oneParamSignedLineFactorDot g (b,x)
    let vb := if b then v else -(R t v)
    let L := oneParamSignedOperatorWordDot R U (oneParamSignedWordInverseDot suf) vb
    let V := oneParamSignedOperatorWordDot R U pre (oneParamSignedOperatorFactorDot R U (b,t) vb)
    HasDerivAt (fun s : ℝ=>e (C.chart (((P*a t)*Q)⁻¹*((P*a (t+s))*Q)))) (S L) 0 ∧
    HasDerivAt (fun s : ℝ=>e (C.chart (((P*a (t+s))*Q)*((P*a t)*Q)⁻¹))) (S V) 0 ∧
    ‖L‖≤(2:ℝ)^suf.length*(2*‖v‖) ∧
    ‖V‖≤(2:ℝ)^pre.length*(2*(2*‖v‖)) := by
  let P := oneParamSignedLineWordDot g pre
  let Q := oneParamSignedLineWordDot g suf
  let a := fun x : ℝ=>oneParamSignedLineFactorDot g (b,x)
  let wb := if b then w else -(oneParamActualGroupAdDot C (g t) w)
  let vb := if b then v else -(R t v)
  let aR := oneParamSignedOperatorFactorDot R U (b,t)
  let PR := oneParamSignedOperatorWordDot R U pre
  let QI := oneParamSignedOperatorWordDot R U (oneParamSignedWordInverseDot suf)
  have hP' := oneParamActualSignedWord_adjoint_reconstruct_dot C e g S R U T hConj hAd hNorm pre hPrefix
  have hQ' := oneParamActualSignedWord_adjoint_reconstruct_dot C e g S R U T hConj hAd hNorm
    (oneParamSignedWordInverseDot suf) (oneParamSignedWordInverse_times_dot suf T hSuffix)
  have hPconj : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C P) 0 := hP'.1
  have hPad : (oneParamActualCoordinateAdDot C e P).comp S=S.comp PR := hP'.2.1
  have hPnorm : ‖PR‖≤(2:ℝ)^pre.length := hP'.2.2
  have hQi : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C Q⁻¹) 0 := by
    change DifferentiableAt ℝ (oneParamActualGroupConjugationDot C ((oneParamSignedLineWordDot g suf)⁻¹)) 0
    rw [←oneParamSignedLineWord_inverse_dot g suf]
    exact hQ'.1
  have hQad : (oneParamActualCoordinateAdDot C e Q⁻¹).comp S=S.comp QI := by
    change (oneParamActualCoordinateAdDot C e ((oneParamSignedLineWordDot g suf)⁻¹)).comp S=S.comp QI
    rw [←oneParamSignedLineWord_inverse_dot g suf]
    exact hQ'.2.1
  have hQnorm : ‖QI‖≤(2:ℝ)^suf.length := by
    simpa only [oneParamSignedWordInverse_length_dot] using hQ'.2.2
  have ha : ContinuousAt a t := by
    cases b with
    | false => exact hCont.inv
    | true => exact hCont
  have hAconj : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (a t)) 0 := by
    cases b with
    | false => exact (hConj t ht).2
    | true => exact (hConj t ht).1
  have hA : HasDerivAt (fun s : ℝ=>C.chart ((a t)⁻¹*a (t+s))) wb 0 := by
    cases b with
    | false =>
      exact oneParamActualInverse_leftIncrement_hasDerivAt_dot C g t w hCont (hConj t ht).1 hBody
    | true => exact hBody
  have hVec : e (oneParamActualGroupAdDot C (g t) w)=S (R t v) :=
    oneParamActualCoordinateAd_reconstruct_vector_dot C e (g t) S (R t) (hAd t ht).1 w v hv
  have hWb : e wb=S vb := by
    cases b with
    | false =>
      change e (-(oneParamActualGroupAdDot C (g t) w))=S (-(R t v))
      simp only [map_neg,hVec]
    | true => exact hv
  have hAad : (oneParamActualCoordinateAdDot C e (a t)).comp S=S.comp aR := by
    cases b with
    | false => exact (hAd t ht).2
    | true => exact (hAd t ht).1
  have hAnorm : ‖aR‖≤2 := by
    cases b with
    | false => exact (hNorm t ht).2
    | true => exact (hNorm t ht).1
  have hVbnorm : ‖vb‖≤2*‖v‖ := by
    cases b with
    | false =>
      change ‖-(R t v)‖≤2*‖v‖
      rw [norm_neg]
      exact ((R t).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hNorm t ht).1 (norm_nonneg _))
    | true =>
      change ‖v‖≤2*‖v‖
      linarith [norm_nonneg v]
  obtain ⟨hL,hV⟩ := oneParamActualWordVariable_increments_hasDerivAt_dot C P Q a t wb ha hPconj hQi hAconj hA
  have hLV : e (oneParamActualGroupAdDot C Q⁻¹ wb)=S (QI vb) :=
    oneParamActualCoordinateAd_reconstruct_vector_dot C e Q⁻¹ S QI hQad wb vb hWb
  have hAV : e (oneParamActualGroupAdDot C (a t) wb)=S (aR vb) :=
    oneParamActualCoordinateAd_reconstruct_vector_dot C e (a t) S aR hAad wb vb hWb
  have hPV : e (oneParamActualGroupAdDot C P (oneParamActualGroupAdDot C (a t) wb))=
      S (PR (aR vb)) :=
    oneParamActualCoordinateAd_reconstruct_vector_dot C e P S PR hPad
      (oneParamActualGroupAdDot C (a t) wb) (aR vb) hAV
  have hL' : HasDerivAt (fun s : ℝ=>e (C.chart (((P*a t)*Q)⁻¹*((P*a (t+s))*Q))))
      (e (oneParamActualGroupAdDot C Q⁻¹ wb)) 0 :=
    e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hL
  have hV' : HasDerivAt (fun s : ℝ=>e (C.chart (((P*a (t+s))*Q)*((P*a t)*Q)⁻¹)))
      (e (oneParamActualGroupAdDot C P (oneParamActualGroupAdDot C (a t) wb))) 0 :=
    e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hV
  rw [hLV] at hL'
  rw [hPV] at hV'
  refine ⟨hL',hV',?_,?_⟩
  · exact (QI.le_opNorm vb).trans
      (mul_le_mul hQnorm hVbnorm (norm_nonneg _) (by positivity))
  · have hAb : ‖aR vb‖≤2*(2*‖v‖) :=
      (aR.le_opNorm vb).trans (mul_le_mul hAnorm hVbnorm (norm_nonneg _) (by norm_num))
    exact (PR.le_opNorm (aR vb)).trans
      (mul_le_mul hPnorm hAb (norm_nonneg _) (by positivity))

end Columns

#check oneParamSignedLineFactorDot
#print axioms oneParamSignedLineFactorDot
#check oneParamSignedLineWordDot
#print axioms oneParamSignedLineWordDot
#check oneParamSignedWordInverseDot
#print axioms oneParamSignedWordInverseDot
#check oneParamSignedLineWord_append_dot
#print axioms oneParamSignedLineWord_append_dot
#check oneParamSignedLineFactor_flip_dot
#print axioms oneParamSignedLineFactor_flip_dot
#check oneParamSignedLineWord_inverse_dot
#print axioms oneParamSignedLineWord_inverse_dot
#check oneParamSignedWordInverse_length_dot
#print axioms oneParamSignedWordInverse_length_dot
#check oneParamSignedWordInverse_times_dot
#print axioms oneParamSignedWordInverse_times_dot
#check oneParamSignedOperatorFactorDot
#print axioms oneParamSignedOperatorFactorDot
#check oneParamSignedOperatorWordDot
#print axioms oneParamSignedOperatorWordDot
#check oneParamActualCoordinateAd_reconstruct_vector_dot
#print axioms oneParamActualCoordinateAd_reconstruct_vector_dot
#check oneParamActualGroupConjugation_one_differentiable_dot
#print axioms oneParamActualGroupConjugation_one_differentiable_dot
#check oneParamActualSignedWord_adjoint_reconstruct_dot
#print axioms oneParamActualSignedWord_adjoint_reconstruct_dot
#check oneParamActualWordVariable_increments_hasDerivAt_dot
#print axioms oneParamActualWordVariable_increments_hasDerivAt_dot
#check oneParamActualSignedLineWord_columns_dot
#print axioms oneParamActualSignedLineWord_columns_dot

end Wigner.Supplement51.Parametric
