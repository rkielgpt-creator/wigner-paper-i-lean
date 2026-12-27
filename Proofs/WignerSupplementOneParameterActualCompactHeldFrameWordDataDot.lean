module
public import WignerSupplementOneParameterActualSignedWordColumnsDot
public import WignerSupplementOneParameterActualCompactAdjointODEFrameDot
public import WignerSupplementOneParameterActualNormalizedAdjointInverseDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Wigner.SupplementPV
open scoped Topology Ring

section Data
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ))
  (g : ℝ→ℝ→G) {p : ℝ}
  (A : OneParamWordBodyChartDot (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap) p
    (oneParamActualChartCoordinateBracketDot C e))
  (δ u : ℝ) (F : oneParamWordPointFrameDot A δ u) (J : ℕ→ℝ) (T r : ℝ)

/-- True data for one actual pointwise held frame of the compact
analytic line family. Both forward and inverse normalized adjoints
are actual operators (the inverse is Ring.inverse of the forward
solution), reconstruct the genuine group adjoints on the same
frame, and obey the exact physical differential equations.
The frame is never differentiated as the parameter or scale varies. -/
structure OneParamActualLineHeldFrameDataDot where
  radius_pos : 0<r
  radius_le_time : r≤T
  time_le_chart : T≤A.radius
  parameter_near : |u-p|≤A.radius
  scale_mem : δ∈Icc (0:ℝ) 1
  nonnegative : ∀ n,0≤J n
  body_jets : ∀ n : ℕ,∀ t : ℝ,|t|≤T →
    ‖iteratedFDeriv ℝ n (oneParamNormalizedBodyInFrameDot A δ u F) t‖≤J n
  bracket_bound : ∀ i j : Fin (oneParamWordPointRankDot A δ u),
    ‖oneParamNormalizedBracketInFrameDot A δ u F i j‖≤J 0
  body_reconstruct : ∀ t : ℝ,|t|≤T →
    e (δ • oneParamLineBodyDot C g (δ*t) u) =
      oneParamNormalizedFrameReconstructDot A δ u F
        (oneParamNormalizedBodyInFrameDot A δ u F t)
  continuous_line : Continuous (fun t : ℝ=>g u (δ*t))
  true_increment : ∀ t∈Ioo (-r) r,
    HasDerivAt (fun s : ℝ=>C.chart ((g u (δ*t))⁻¹*g u (δ*(t+s))))
      (δ • oneParamLineBodyDot C g (δ*t) u) 0
  R : ℝ→(Fin (oneParamWordPointRankDot A δ u)→ℝ) →L[ℝ] (Fin (oneParamWordPointRankDot A δ u)→ℝ)
  R_zero : R 0=ContinuousLinearMap.id ℝ _
  inverse_zero : Ring.inverse (R 0)=ContinuousLinearMap.id ℝ _
  forward_ODE : ∀ t∈Ioo (-r) r,
    HasDerivAt R ((R t).comp (oneParamNormalizedFrameAdFieldDot A δ u F t)) t
  inverse_ODE : ∀ t∈Ioo (-r) r,
    HasDerivAt (fun s=>Ring.inverse (R s))
      (-((oneParamNormalizedFrameAdFieldDot A δ u F t).comp (Ring.inverse (R t)))) t
  inverse_left : ∀ t∈Ioo (-r) r,(Ring.inverse (R t)).comp (R t)=ContinuousLinearMap.id ℝ _
  inverse_right : ∀ t∈Ioo (-r) r,(R t).comp (Ring.inverse (R t))=ContinuousLinearMap.id ℝ _
  norm_both : ∀ t∈Ioo (-r) r,‖R t‖≤2 ∧ ‖Ring.inverse (R t)‖≤2
  conjugation_both : ∀ t∈Ioo (-r) r,
    DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (g u (δ*t))) 0 ∧
    DifferentiableAt ℝ (oneParamActualGroupConjugationDot C ((g u (δ*t))⁻¹)) 0
  adjoint_both : ∀ t∈Ioo (-r) r,
    (oneParamActualCoordinateAdDot C e (g u (δ*t))).comp (oneParamNormalizedFrameReconstructDot A δ u F) =
      (oneParamNormalizedFrameReconstructDot A δ u F).comp (R t) ∧
    (oneParamActualCoordinateAdDot C e ((g u (δ*t))⁻¹)).comp (oneParamNormalizedFrameReconstructDot A δ u F) =
      (oneParamNormalizedFrameReconstructDot A δ u F).comp (Ring.inverse (R t))

/-- The actual normalized signed-word adjoint and all actual
single-coordinate columns on this held frame, with one common
fixed-order body cap. No external differentiability, inverse,
physical adjoint, or actual body premise remains. -/
theorem oneParamHeldFrame_actual_signed_word_columns_dot
    (D : OneParamActualLineHeldFrameDataDot C e g A δ u F J T r)
    (pre suf : List (Bool×ℝ))
    (hPre : ∀ a∈pre,a.2∈Ioo (-r) r) (hSuf : ∀ a∈suf,a.2∈Ioo (-r) r)
    (b : Bool) (t : ℝ) (ht : t∈Ioo (-r) r) :
    let h := fun s : ℝ=>g u (δ*s)
    let P := oneParamSignedLineWordDot h pre
    let Q := oneParamSignedLineWordDot h suf
    let a := fun x : ℝ=>oneParamSignedLineFactorDot h (b,x)
    let U := fun s=>Ring.inverse (D.R s)
    let v := oneParamNormalizedBodyInFrameDot A δ u F t
    let vb := if b then v else -(D.R t v)
    let L := oneParamSignedOperatorWordDot D.R U (oneParamSignedWordInverseDot suf) vb
    let V := oneParamSignedOperatorWordDot D.R U pre (oneParamSignedOperatorFactorDot D.R U (b,t) vb)
    let S := oneParamNormalizedFrameReconstructDot A δ u F
    HasDerivAt (fun s : ℝ=>e (C.chart (((P*a t)*Q)⁻¹*((P*a (t+s))*Q)))) (S L) 0 ∧
    HasDerivAt (fun s : ℝ=>e (C.chart (((P*a (t+s))*Q)*((P*a t)*Q)⁻¹))) (S V) 0 ∧
    ‖L‖≤(2:ℝ)^suf.length*(2*J 0) ∧ ‖V‖≤(2:ℝ)^pre.length*(2*(2*J 0)) := by
  let h := fun s : ℝ=>g u (δ*s)
  let S := oneParamNormalizedFrameReconstructDot A δ u F
  let R := D.R
  let U := fun s=>Ring.inverse (R s)
  let v := oneParamNormalizedBodyInFrameDot A δ u F t
  let w := δ • oneParamLineBodyDot C g (δ*t) u
  let vb := if b then v else -(R t v)
  let L := oneParamSignedOperatorWordDot R U (oneParamSignedWordInverseDot suf) vb
  let V := oneParamSignedOperatorWordDot R U pre (oneParamSignedOperatorFactorDot R U (b,t) vb)
  have hT : |t|≤T := (abs_lt.mpr ht).le.trans D.radius_le_time
  have hv : e w=S v := D.body_reconstruct t hT
  have hVnorm : ‖v‖≤J 0 := by simpa only [norm_iteratedFDeriv_zero] using D.body_jets 0 t hT
  obtain ⟨hL,hV,hLn,hVn⟩ := oneParamActualSignedLineWord_columns_dot C e h S R U (Ioo (-r) r)
    D.conjugation_both D.adjoint_both D.norm_both pre suf hPre hSuf b t ht
    D.continuous_line.continuousAt w v hv (D.true_increment t ht)
  refine ⟨hL,hV,?_,?_⟩
  · exact hLn.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVnorm (by norm_num)) (by positivity))
  · exact hVn.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hVnorm (by norm_num)) (by norm_num)) (by positivity))

/-- The actual signed finite-word adjoint receiver on the very
same data and radius, independent of any selected factor. -/
theorem oneParamHeldFrame_actual_signed_word_adjoint_dot
    (D : OneParamActualLineHeldFrameDataDot C e g A δ u F J T r)
    (word : List (Bool×ℝ)) (hWord : ∀ a∈word,a.2∈Ioo (-r) r) :
    let h := fun s : ℝ=>g u (δ*s)
    let S := oneParamNormalizedFrameReconstructDot A δ u F
    let R := D.R
    let U := fun s=>Ring.inverse (R s)
    DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (oneParamSignedLineWordDot h word)) 0 ∧
    (oneParamActualCoordinateAdDot C e (oneParamSignedLineWordDot h word)).comp S =
      S.comp (oneParamSignedOperatorWordDot R U word) ∧
    ‖oneParamSignedOperatorWordDot R U word‖≤(2:ℝ)^word.length :=
  oneParamActualSignedWord_adjoint_reconstruct_dot C e _ _ D.R _ (Ioo (-r) r)
    D.conjugation_both D.adjoint_both D.norm_both word hWord

end Data

section Compact
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) (g : ℝ→ℝ→G)

/-- For the original compact one-real-parameter analytic family,
there is one actual common time collar and one collection of
fixed-order derivative caps, before all physical parameters and
scales. At each chosen finite original word chart the actual
variable-rank frame carries the true signed normalized adjoint and
single-factor left/right differential columns. This discharges
the physical group and true increment premises of the word
receiver. No frame inverse bound or extra nondegeneracy premise
is inserted. -/
theorem oneParamActualLine_compact_held_frame_word_data_dot
    (K : Set ℝ) (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g) :
    let e := oneParamActualChartCoordinateEquivDot E
    ∃ (A : OneParamWordBodyChartCompactCoverDot
        (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap)
        (oneParamActualChartCoordinateBracketDot C e) K)
      (J : ℕ→ℝ) (T r : ℝ), 0<T ∧ T≤A.radius ∧ 0<r ∧ r≤T ∧ (∀ n,0≤J n) ∧
      ∀ u∈K,∃ p∈A.selected,∀ δ∈Icc (0:ℝ) 1,
        ∃ F : oneParamWordPointFrameDot (A.chart p) δ u,
          Nonempty (OneParamActualLineHeldFrameDataDot C e g (A.chart p) δ u F J T r) := by
  let e := oneParamActualChartCoordinateEquivDot E
  let m := Module.finrank ℝ E
  obtain ⟨A,J,T,ε,hT,hTA,hε,hεT,hJ,hFrame⟩ := oneParamActualLine_uniform_frame_adjoint_dot C g K hK hg
  let L := (m:ℝ)^2*(J 0)^2
  have hL : 0≤L := by positivity
  obtain ⟨σ,hσ,hσε,hUp⟩ := oneParamActualLine_uniform_inverse_upgrade_dot C g e K hK hg ε L hε hL
  obtain ⟨R₀,hR₀,hReg⟩ := oneParamActualLine_adjoint_regularity_collar_dot C g K hK hg
  let r := min σ R₀
  have hr : 0<r := lt_min hσ hR₀
  have hrσ : r≤σ := min_le_left _ _
  have hrR : r≤R₀ := min_le_right _ _
  have hrε : r≤ε := hrσ.trans hσε.le
  have hrT : r≤T := hrε.trans hεT
  have hsub : Ioo (-r) r⊆Ioo (-σ) σ := Ioo_subset_Ioo (neg_le_neg hrσ) hrσ
  have hsub' : Ioo (-r) r⊆Ioo (-ε) ε := Ioo_subset_Ioo (neg_le_neg hrε) hrε
  refine ⟨A,J,T,r,hT,hTA,hr,hrT,hJ,?_⟩
  intro u hu
  obtain ⟨p,hp,hNear,hF⟩ := hFrame u hu
  let B := A.chart p
  have hTB : T≤B.radius := hTA.trans ((A.radius_half p hp).trans
    (div_le_self B.radius_pos.le one_le_two))
  refine ⟨p,hp,?_⟩
  intro δ hδ
  obtain ⟨F,hBracket,hJet,R,hR₀',hR⟩ := hF δ hδ
  let S := oneParamNormalizedFrameReconstructDot B δ u F
  let D := oneParamNormalizedFrameAdFieldDot B δ u F
  have hBound (t : ℝ) (ht : t∈Ioo (-ε) ε) : ‖D t‖≤L := by
    have hBody : ‖oneParamNormalizedBodyInFrameDot B δ u F t‖≤J 0 := by
      simpa only [norm_iteratedFDeriv_zero] using hJet 0 t ((abs_lt.mpr ht).le.trans hεT)
    exact oneParamNormalizedFrameAdField_norm_le_dot B δ u F (hJ 0) hBody hBracket
  have hForw (t : ℝ) (ht : t∈Ioo (-ε) ε) :
      ‖R t-ContinuousLinearMap.id ℝ _‖≤1 ∧ HasDerivAt R ((R t).comp (D t)) t :=
    ⟨(hR t ht).1,(hR t ht).2.1⟩
  have hAd (t : ℝ) (ht : t∈Ioo (-ε) ε) :
      (oneParamActualCoordinateAdDot C e (g u (δ*t))).comp S=S.comp (R t) :=
    (hR t ht).2.2
  have hInv := hUp u hu δ hδ (oneParamWordPointRankDot B δ u) S R D hR₀' hForw hBound hAd
  have hBody (t : ℝ) (ht : |t|≤T) :
      e (δ • oneParamLineBodyDot C g (δ*t) u)=S (oneParamNormalizedBodyInFrameDot B δ u F t) := by
    rw [map_smul]
    exact (oneParamNormalizedBodyInFrame_reconstruct_dot B δ u F hδ (ht.trans hTB) hNear).symm
  have hInc (t : ℝ) (ht : t∈Ioo (-r) r) :
      HasDerivAt (fun s : ℝ=>C.chart ((g u (δ*t))⁻¹*g u (δ*(t+s))))
        (δ • oneParamLineBodyDot C g (δ*t) u) 0 := by
    have hδt : |δ*t|≤R₀ := by
      rw [abs_mul,abs_of_nonneg hδ.1]
      exact (mul_le_of_le_one_left (abs_nonneg t) hδ.2).trans ((abs_lt.mpr ht).le.trans hrR)
    exact oneParamActualScaledLine_leftIncrement_hasDerivAt_dot C g u δ t
      (hReg u hu (δ*t) hδt).2.2.2.2.2
  have hCont : Continuous (fun t : ℝ=>g u (δ*t)) :=
    (hg.continuous u hu).comp (continuous_const.mul continuous_id)
  refine ⟨F,⟨{
    radius_pos := hr
    radius_le_time := hrT
    time_le_chart := hTB
    parameter_near := hNear
    scale_mem := hδ
    nonnegative := hJ
    body_jets := hJet
    bracket_bound := hBracket
    body_reconstruct := hBody
    continuous_line := hCont
    true_increment := hInc
    R := R
    R_zero := hR₀'
    inverse_zero := hInv.1
    forward_ODE := fun t ht=>(hForw t (hsub' ht)).2
    inverse_ODE := ?_
    inverse_left := ?_
    inverse_right := ?_
    norm_both := ?_
    conjugation_both := ?_
    adjoint_both := ?_ }⟩⟩
  · intro t ht
    exact (hInv.2 t (hsub ht)).2.2.2.2.1
  · intro t ht
    exact (hInv.2 t (hsub ht)).1
  · intro t ht
    exact (hInv.2 t (hsub ht)).2.1
  · intro t ht
    have h := hInv.2 t (hsub ht)
    exact ⟨h.2.2.2.1,h.2.2.1⟩
  · intro t ht
    have h := hInv.2 t (hsub ht)
    exact ⟨h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩
  · intro t ht
    exact (hInv.2 t (hsub ht)).2.2.2.2.2.2.2

end Compact

#check OneParamActualLineHeldFrameDataDot
#print axioms OneParamActualLineHeldFrameDataDot
#check oneParamHeldFrame_actual_signed_word_columns_dot
#print axioms oneParamHeldFrame_actual_signed_word_columns_dot
#check oneParamHeldFrame_actual_signed_word_adjoint_dot
#print axioms oneParamHeldFrame_actual_signed_word_adjoint_dot
#check oneParamActualLine_compact_held_frame_word_data_dot
#print axioms oneParamActualLine_compact_held_frame_word_data_dot

end Wigner.Supplement51.Parametric
