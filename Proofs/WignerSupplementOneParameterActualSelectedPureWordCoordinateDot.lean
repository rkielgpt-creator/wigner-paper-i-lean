module

public import WignerSupplementOneParameterActualIntrinsicAdjointCommutatorDot
public import WignerSupplementOneParameterActualNormalizedAdjointAllJetsDot
public import WignerSupplementSymmetricRadialAdjointRecurrenceDot
public import WignerSupplementActualSignedWordContractedGeometricDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Finset Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology ContDiff BigOperators Ring

/-- Encode an actual one-line original bracket word as a first-axis
pure word. The index j of a body leaf is retained; its radial
Taylor coefficient is j+1. There is no auxiliary second curve. -/
def oneParamIntrinsicPureWordDot : OneParamBracketWordDot → PureBigradedBracketWordDot :=
  OneParamBracketWordDot.rec PureBigradedBracketWordDot.first
    (fun _ _ u v=>PureBigradedBracketWordDot.bracket u v)

theorem oneParamIntrinsicPureWord_degree_dot (w : OneParamBracketWordDot) :
    pureWordDegreeDot (oneParamIntrinsicPureWordDot w)=(oneParamBracketWordDegreeDot w,0) := by
  induction w with
  | leaf j => rfl
  | bracket u v hu hv =>
    change ((pureWordDegreeDot (oneParamIntrinsicPureWordDot u)).1+
        (pureWordDegreeDot (oneParamIntrinsicPureWordDot v)).1,
      (pureWordDegreeDot (oneParamIntrinsicPureWordDot u)).2+
        (pureWordDegreeDot (oneParamIntrinsicPureWordDot v)).2)=_
    rw [hu,hv]; rfl

/-- The ordinary Taylor coefficient of the actual radial velocity
t·v(t) at index j+1 is precisely the actual ordinary body
coefficient of order j. -/
theorem oneParamOrdinaryTaylorCoeff_radial_succ_dot {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : ℝ→V) (hv : ContDiffAt ℝ ∞ v 0) (j : ℕ) :
    ordinaryTaylorCoeffDot (fun t=>t • v t) (j+1)=ordinaryTaylorCoeffDot v j := by
  rw [ordinaryTaylorCoeff_smul_dot (fun t : ℝ=>t) v (j+1) contDiffAt_id hv]
  rw [Finset.sum_eq_single 1]
  · simp [ordinaryTaylorCoeff_id_dot]
  · intro k _ hk
    simp [ordinaryTaylorCoeff_id_dot,hk]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by omega)))

/-- Literal finite original word transport under an injective or
noninjective continuous synthesis with the genuine bracket
intertwiner. Every leaf degree is j+1, and each bracket adds
the degrees; no ambient Lie-ring instance or split grading is
assumed. The actual held-frame application proves the leaf and
bracket inputs below from physical data. -/
theorem oneParamIntrinsicPureWord_transport_dot {m n : ℕ}
    (f : ℝ→ℝ→Fin m→ℝ)
    (B₀ : (Fin m→ℝ)→L[ℝ](Fin m→ℝ)→L[ℝ](Fin m→ℝ))
    (B : (Fin n→ℝ)→L[ℝ](Fin n→ℝ)→L[ℝ](Fin n→ℝ))
    (S : (Fin n→ℝ)→L[ℝ](Fin m→ℝ)) (L : ℕ→Fin n→ℝ)
    (δ x : ℝ)
    (hLeaf : ∀ j,S (L (j+1))=δ^(j+1) • oneParamLineTaylorLeafDot f j x)
    (hBracket : ∀ u v,S (B u v)=B₀ (S u) (S v))
    (w : OneParamBracketWordDot) :
    S (pureWordEvalDot (forgetContinuousBracketDot B) L L (oneParamIntrinsicPureWordDot w)) =
      δ^(oneParamBracketWordDegreeDot w) • oneParamLineBracketWordDot f B₀ w x := by
  induction w with
  | leaf j => exact hLeaf j
  | bracket u v hu hv =>
    change S (B (pureWordEvalDot (forgetContinuousBracketDot B) L L (oneParamIntrinsicPureWordDot u))
        (pureWordEvalDot (forgetContinuousBracketDot B) L L (oneParamIntrinsicPureWordDot v))) =
      δ^(oneParamBracketWordDegreeDot u+oneParamBracketWordDegreeDot v) •
        B₀ (oneParamLineBracketWordDot f B₀ u x) (oneParamLineBracketWordDot f B₀ v x)
    rw [hBracket,hu,hv]
    rw [map_smul,map_smul]
    change δ^(oneParamBracketWordDegreeDot v) • (δ^(oneParamBracketWordDegreeDot u) •
      B₀ (oneParamLineBracketWordDot f B₀ u x) (oneParamLineBracketWordDot f B₀ v x)) = _
    rw [smul_smul,mul_comm,pow_add]

section Actual
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ))
  (g : ℝ→ℝ→G) {p : ℝ}
  (A : OneParamWordBodyChartDot (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap) p
    (oneParamActualChartCoordinateBracketDot C e))
  (δ x : ℝ) (F : oneParamWordPointFrameDot A δ x) (J : ℕ→ℝ) (T r : ℝ)
  (P : OneParamActualLineHeldFrameDataDot C e g A δ x F J T r)
include P

/-- Actual normalized radial body coefficient in the genuine
held frame. The ambient leaf is the ordinary Taylor coefficient
of the actual unscaled line body, with exactly one additional
scale factor from its logarithmic derivative. It is not a formal
assigned generator. -/
theorem oneParamHeldFrame_actual_radial_leaf_reconstruct_dot
    (K : Set ℝ) (hg : PaperAnalyticGroupFamilyDot C K g) (hx : x∈K) (j : ℕ) :
    let v := oneParamNormalizedBodyInFrameDot A δ x F
    let L := ordinaryTaylorCoeffDot (fun t=>t • v t)
    let S := oneParamNormalizedFrameReconstructDot A δ x F
    S (L (j+1)) =
      δ^(j+1) • oneParamLineTaylorLeafDot
        (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap) j x := by
  let v := oneParamNormalizedBodyInFrameDot A δ x F
  let S := oneParamNormalizedFrameReconstructDot A δ x F
  let f := fun t : ℝ=>oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap t x
  have hV : AnalyticAt ℝ v 0 :=
    oneParamNormalizedBodyInFrame_analytic_dot A δ x F P.scale_mem
      (by simpa only [abs_zero] using A.radius_pos.le) P.parameter_near
  have hA : AnalyticAt ℝ (fun z : ℝ×ℝ=>
      oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap z.1 z.2) (0,x) :=
    AnalyticAt.pi (fun k=>oneParamLine_body_coordinate_analytic_dot C g e.toContinuousLinearMap K hg x hx k)
  have hLine : AnalyticAt ℝ (fun t : ℝ=>(t,x)) 0 := analyticAt_id.prod analyticAt_const
  have hF : AnalyticAt ℝ f 0 := hA.comp (f := fun t : ℝ=>(t,x)) (x := 0) hLine
  have hT : 0<T := P.radius_pos.trans_le P.radius_le_time
  have hEq : (fun t : ℝ=>S (v t)) =ᶠ[𝓝 (0:ℝ)] (fun t=>δ • f (δ*t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0:ℝ)∈Ioo (-T) T from ⟨by linarith,hT⟩)] with t ht
    have h := P.body_reconstruct t (abs_lt.mpr ht).le
    change e (δ • oneParamLineBodyDot C g (δ*t) x)=S (v t) at h
    rw [map_smul] at h
    exact h.symm
  have hC := ordinaryTaylorCoeff_congr_dot hEq j
  change ordinaryTaylorCoeffDot (fun t=>S (v t)) j=ordinaryTaylorCoeffDot (fun t=>δ • f (δ*t)) j at hC
  rw [ordinaryTaylorCoeff_clm_comp_dot S v j hV.contDiffAt,
    ordinaryTaylorCoeff_smul_actual_scale_dot f hF δ j] at hC
  have hLeaf : ordinaryTaylorCoeffDot f j =
      oneParamLineTaylorLeafDot (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap) j x := by
    funext l
    let Q : (Fin m→ℝ)→L[ℝ]ℝ := ContinuousLinearMap.proj l
    have h := ordinaryTaylorCoeff_clm_comp_dot Q f j hF.contDiffAt
    exact h.symm
  change S (ordinaryTaylorCoeffDot (fun t=>t • v t) (j+1))=_
  rw [oneParamOrdinaryTaylorCoeff_radial_succ_dot v hV.contDiffAt,hC,hLeaf]

/-- The literal original word evaluation in the actual normalized
held frame reconstructs to the original finite scaled word,
with exact degree and coefficient factors. -/
theorem oneParamHeldFrame_actual_pure_word_reconstruct_dot
    (K : Set ℝ) (hg : PaperAnalyticGroupFamilyDot C K g) (hx : x∈K)
    (w : OneParamBracketWordDot) :
    let v := oneParamNormalizedBodyInFrameDot A δ x F
    let L := ordinaryTaylorCoeffDot (fun t=>t • v t)
    let B := oneParamNormalizedFrameBilinearDot A δ x F
    let S := oneParamNormalizedFrameReconstructDot A δ x F
    S (pureWordEvalDot (forgetContinuousBracketDot B) L L (oneParamIntrinsicPureWordDot w)) =
      δ^(oneParamBracketWordDegreeDot w) • oneParamLineBracketWordDot
        (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap)
        (oneParamActualChartCoordinateBracketDot C e) w x := by
  have hBall : x∈Metric.closedBall p A.table.radius := by
    rw [Metric.mem_closedBall,Real.dist_eq]
    exact P.parameter_near.trans A.radius_table
  exact oneParamIntrinsicPureWord_transport_dot _ _ _
    (oneParamNormalizedFrameReconstructDot A δ x F)
    (ordinaryTaylorCoeffDot (fun t=>t • oneParamNormalizedBodyInFrameDot A δ x F t)) δ x
    (oneParamHeldFrame_actual_radial_leaf_reconstruct_dot C e g A δ x F J T r P K hg hx)
    (oneParamNormalizedFrameBilinear_reconstruct_dot A δ x F hBall) w

/-- Each selected original finite word is literally the corresponding
coordinate unit vector in its same actual pointwise maximum frame.
This remains valid when the generated rank varies or is zero
(the assertion then has no coordinate indices). -/
theorem oneParamHeldFrame_actual_selected_pure_word_coordinate_dot
    (K : Set ℝ) (hg : PaperAnalyticGroupFamilyDot C K g) (hx : x∈K)
    (k : Fin (oneParamWordPointRankDot A δ x)) :
    let v := oneParamNormalizedBodyInFrameDot A δ x F
    let L := ordinaryTaylorCoeffDot (fun t=>t • v t)
    let B := oneParamNormalizedFrameBilinearDot A δ x F
    pureWordEvalDot (forgetContinuousBracketDot B) L L
      (oneParamIntrinsicPureWordDot (F.pick k).1) =
      (Pi.single k (1:ℝ) : Fin (oneParamWordPointRankDot A δ x)→ℝ) := by
  let S := oneParamNormalizedFrameReconstructDot A δ x F
  let w := oneParamWordBodyChartScaledColumnDot A δ x
  have hSynth : S (Pi.single k (1:ℝ))=w (F.pick k) := by
    change (∑ j : Fin (oneParamWordPointRankDot A δ x),
      (Pi.single k (1:ℝ) : Fin (oneParamWordPointRankDot A δ x)→ℝ) j • w (F.pick j))=_
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  apply oneParamNormalizedFrameReconstruct_injective_dot A δ x F
  rw [oneParamHeldFrame_actual_pure_word_reconstruct_dot C e g A δ x F J T r P K hg hx,hSynth]; rfl

/-- Actual inverse adjoint ODE gives the genuine ordinary radial
coefficient recursion on the same held frame. This uses the true
inverse (not a new formal power series or artificial Lie algebra).
The commutator needed for polynomial certificates is the actual
intrinsic source31 result, invoked by the rank receiver next. -/
theorem oneParamHeldFrame_actual_radial_adjoint_coeff_dot :
    let v := oneParamNormalizedBodyInFrameDot A δ x F
    let L := fun t=>t • v t
    let B := oneParamNormalizedFrameBilinearDot A δ x F
    let U := fun t=>Ring.inverse (P.R t)
    FormalRadialAdjointDot (forgetContinuousBracketDot B)
      (ordinaryTaylorCoeffDot L) (fun n=>(ordinaryTaylorCoeffDot U n).toLinearMap) := by
  let v := oneParamNormalizedBodyInFrameDot A δ x F
  let L := fun t : ℝ=>t • v t
  let B := oneParamNormalizedFrameBilinearDot A δ x F
  let U := fun t : ℝ=>Ring.inverse (P.R t)
  have hV : ContDiffAt ℝ ∞ v 0 :=
    (oneParamNormalizedBodyInFrame_analytic_dot A δ x F P.scale_mem
      (by simpa only [abs_zero] using A.radius_pos.le) P.parameter_near).contDiffAt
  have hL : ContDiffAt ℝ ∞ L 0 := contDiffAt_id.smul hV
  have hzero : (0:ℝ)∈Ioo (-r) r := ⟨by linarith [P.radius_pos],P.radius_pos⟩
  have hUt := (oneParamHeldFrame_actual_adjoint_all_jets_dot C e g A δ x F J T r P).2.1
  have hU : ContDiffAt ℝ ∞ U 0 := (hUt 0 hzero).contDiffAt (isOpen_Ioo.mem_nhds hzero)
  have hODE : (fun t=>t • deriv U t) =ᶠ[𝓝 (0:ℝ)] (fun t=>-(B (L t)*U t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hzero] with t ht
    rw [(P.inverse_ODE t ht).deriv]
    change t • -(B (v t)*U t)=-(B (t • v t)*U t)
    rw [map_smul,smul_mul_assoc,smul_neg]
  exact formalRadialAdjoint_of_actual_ode_dot B L U hL hU (by simp [L]) P.inverse_zero hODE

end Actual

#print axioms oneParamIntrinsicPureWord_degree_dot
#print axioms oneParamOrdinaryTaylorCoeff_radial_succ_dot
#print axioms oneParamIntrinsicPureWord_transport_dot
#print axioms oneParamHeldFrame_actual_radial_leaf_reconstruct_dot
#print axioms oneParamHeldFrame_actual_pure_word_reconstruct_dot
#print axioms oneParamHeldFrame_actual_selected_pure_word_coordinate_dot
#print axioms oneParamHeldFrame_actual_radial_adjoint_coeff_dot

end Wigner.Supplement51.Parametric
