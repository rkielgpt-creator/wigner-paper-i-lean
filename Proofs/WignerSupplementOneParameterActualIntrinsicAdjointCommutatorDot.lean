module
public import WignerSupplementOneParameterActualCompactHeldFrameWordDataDot
public import WignerSupplementOneParameterActualIntrinsicAdjointCommutatorCoreDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Wigner.SupplementPV
open scoped Topology

section HeldFrame
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ))
  (g : ℝ→ℝ→G) {p : ℝ}
  (A : OneParamWordBodyChartDot (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap) p
    (oneParamActualChartCoordinateBracketDot C e))
  (δ x : ℝ) (F : oneParamWordPointFrameDot A δ x) (J : ℕ→ℝ) (T r : ℝ)

/-- Actual hComm on the literal normalized variable-rank held
frame, transferred by the exact injective synthesis and exact
bilinear reconstruction. It is a genuine identity of the actual
dAd coefficient table and is not an extra rank hypothesis. -/
theorem oneParamHeldFrame_actual_bracket_commutator_dot
    (P : OneParamActualLineHeldFrameDataDot C e g A δ x F J T r)
    (w u : Fin (oneParamWordPointRankDot A δ x)→ℝ) :
    oneParamNormalizedFrameBilinearDot A δ x F (oneParamNormalizedFrameBilinearDot A δ x F w u)=
      (oneParamNormalizedFrameBilinearDot A δ x F w).comp (oneParamNormalizedFrameBilinearDot A δ x F u)-
        (oneParamNormalizedFrameBilinearDot A δ x F u).comp (oneParamNormalizedFrameBilinearDot A δ x F w) := by
  let S := oneParamNormalizedFrameReconstructDot A δ x F
  let B := oneParamNormalizedFrameBilinearDot A δ x F
  let K := oneParamActualChartCoordinateBracketDot C e
  have hx : x∈Metric.closedBall p A.table.radius := by
    rw [Metric.mem_closedBall,Real.dist_eq]
    exact P.parameter_near.trans A.radius_table
  have hRecon (a b : Fin (oneParamWordPointRankDot A δ x)→ℝ) :
      S (B a b)=K (S a) (S b) := oneParamNormalizedFrameBilinear_reconstruct_dot A δ x F hx a b
  apply ContinuousLinearMap.ext
  intro v
  apply oneParamNormalizedFrameReconstruct_injective_dot A δ x F
  change S (B (B w u) v)=S (B w (B u v)-B u (B w v))
  calc
    _=K (S (B w u)) (S v) := hRecon (B w u) v
    _=K (K (S w) (S u)) (S v) := by rw [hRecon w u]
    _=K (S w) (K (S u) (S v))-K (S u) (K (S w) (S v)) :=
      DFunLike.congr_fun (oneParamActualChartCoordinateBracket_commutator_dot C e (S w) (S u)) (S v)
    _=K (S w) (S (B u v))-K (S u) (S (B w v)) := by rw [hRecon u v,hRecon w v]
    _=S (B w (B u v))-S (B u (B w v)) := by rw [hRecon w (B u v),hRecon u (B w v)]
    _=_ := (map_sub S _ _).symm

end HeldFrame

#check oneParamHeldFrame_actual_bracket_commutator_dot
#print axioms oneParamHeldFrame_actual_bracket_commutator_dot

end Wigner.Supplement51.Parametric
