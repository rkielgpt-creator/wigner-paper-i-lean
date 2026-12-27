module
public import WignerSupplementActualStreetLiteralReserveMotionDot

@[expose] public section

/-! Actual local analytic collar and fine speed of the complete
moving reserve factor, for both actual physical orders. The
three frozen factors give M^9 and the moving signed atom gives
6τM^4 times the true original fine/coarse ratio. No analytic
chart inverse or extra time-domain extension is assumed. -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet
open Set Matrix Metric InverseCutoff
open scoped Matrix.Norms.Operator Topology ContDiff
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

theorem paperSignedSymmetricAffineAtom_analyticAt_dot {d : ℕ} (X Y : ℝ→Mat d)
    (sign : Bool) (cx ax cy ay t : ℝ)
    (hx : AnalyticAt ℝ (paperSignedPureCurveDot X sign) (cx+ax*t))
    (hy : AnalyticAt ℝ (paperSignedPureCurveDot Y sign) (cy+ay*t)) :
    AnalyticAt ℝ (paperSignedSymmetricAffineAtomDot X Y sign cx ax cy ay) t := by
  have hx' : AnalyticAt ℝ (fun u=>paperSignedPureCurveDot X sign (cx+ax*u)) t :=
    hx.comp (f:=fun u : ℝ => cx+ax*u) (show AnalyticAt ℝ (fun u : ℝ => cx+ax*u) t from
      analyticAt_const.add (analyticAt_const.mul analyticAt_id))
  have hy' : AnalyticAt ℝ (fun u=>paperSignedPureCurveDot Y sign (cy+ay*u)) t :=
    hy.comp (f:=fun u : ℝ => cy+ay*u) (show AnalyticAt ℝ (fun u : ℝ => cy+ay*u) t from
      analyticAt_const.add (analyticAt_const.mul analyticAt_id))
  rw [paperSignedSymmetricAffineAtom_word_dot]
  change AnalyticAt ℝ (fun u=>paperSignedPureCurveDot Y sign (cy+ay*u)*
    (paperSignedPureCurveDot X sign (cx+ax*u)*(paperSignedPureCurveDot Y sign (cy+ay*u)*1))) t
  exact hy'.mul (hx'.mul (hy'.mul analyticAt_const))

/-- Genuine local analytic property at every point of the true
reserve time interval from exactly the same strict argument collar
as the radius-three speed theorem. -/
theorem paperPhysicalReserveAtom_analyticAt_radiusThree_dot {d n : ℕ}
    (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin n) ℝ G) (q : Mat d→ₗ[ℝ] G)
    (X Y : ℝ→Mat d) (τ δc ηc δf ηf z t s R M : ℝ) (axis sign : Bool)
    (hτ : 0<τ) (hδc : 0<δc) (hηc : 0<ηc)
    (hδf : 0<δf ∧ δf≤δc) (hηf : 0<ηf ∧ ηf≤ηc)
    (hR : 3*τ<R) (hz : |z|≤3) (ht : |t|≤3) (hs : |s|≤1)
    (hData : PaperSignedLeftAtomBoundDot G (fun _ : Bool=>b) q
      (fun i=>if i then (fun u=>X ((δc/τ)*u)) else (fun u=>Y ((ηc/τ)*u))) (Ioo (-R) R) M) :
    AnalyticAt ℝ (paperPhysicalSymmetricReserveAtomDot X Y δf ηf z t axis sign) s := by
  have hδ : 0≤δf/δc ∧ δf/δc≤1 := ⟨(div_pos hδf.1 hδc).le,(div_le_one hδc).mpr hδf.2⟩
  have hη : 0≤ηf/ηc ∧ ηf/ηc≤1 := ⟨(div_pos hηf.1 hηc).le,(div_le_one hηc).mpr hηf.2⟩
  have hx₁ := paperEnlargedFrame_fine_path_argument_three_dot τ R (δf/δc) t s hτ hR hδ ht hs
  have hy₁ := paperEnlargedFrame_fine_path_argument_three_dot τ R (ηf/ηc) t s hτ hR hη ht hs
  have hx₀ : τ*(δf/δc)*z∈Ioo (-R) R := by
    simpa only [mul_one] using paperEnlargedFrame_fine_path_argument_three_dot τ R (δf/δc) z 1 hτ hR hδ hz (by simp)
  have hy₀ : τ*(ηf/ηc)*z∈Ioo (-R) R := by
    simpa only [mul_one] using paperEnlargedFrame_fine_path_argument_three_dot τ R (ηf/ηc) z 1 hτ hR hη hz (by simp)
  let cx := if axis then τ*(δf/δc)*z else 0
  let ax := if axis then 0 else τ*(δf/δc)*t
  let cy := if axis then 0 else τ*(ηf/ηc)*z
  let ay := if axis then τ*(ηf/ηc)*t else 0
  have hx : cx+ax*s∈Ioo (-R) R := by cases axis <;> simp [cx,ax] <;> assumption
  have hy : cy+ay*s∈Ioo (-R) R := by cases axis <;> simp [cy,ay] <;> assumption
  rw [paperPhysicalSymmetricReserveAtom_reexpress_dot X Y τ δc ηc δf ηf z t axis sign hτ hδc hηc]
  exact paperSignedSymmetricAffineAtom_analyticAt_dot (fun u=>X ((δc/τ)*u)) (fun u=>Y ((ηc/τ)*u))
    sign cx ax cy ay s (hData.localData true sign (cx+ax*s) hx).1
      (hData.localData false sign (cy+ay*s) hy).1

variable {d : ℕ} {H : Type*} [Group H]

/-- Complete actual represented reserve motion on its literal
closed time interval. Its analytic property supplies an open collar
without requiring derivatives on arbitrary off-support points.
The true normalized speed is at most 6τM^13 times the original
mask-axis ratio, uniformly in the original signed scale comparison. -/
theorem paperStreetActualReserveMotion_analytic_leftSpeed_dot {n : ℕ}
    (ρ : H→*Mat d) (X Y : ℝ→H) (swap axis : Bool) (r : ℝ) (hr : 0<r)
    (i j : MaskIndex) (flip : Bool) (z : ReservedOtherParamDot) (t : ℝ)
    (hz : z∈closedBall (0:ReservedOtherParamDot) 3) (ht : t∈closedBall (0:ℝ) 3)
    (G : LieSubalgebra ℝ (Mat (d+2))) (b : Module.Basis (Fin n) ℝ G)
    (q : Mat (d+2)→ₗ[ℝ] G) (hq : ∀ a : G,q (a:Mat (d+2))=a)
    (τ R M : ℝ) (hτ : 0<τ) (hR : 3*τ<R) (hM : 1≤M)
    (hData : PaperSignedLeftAtomBoundDot G (fun _ : Bool=>b) q
      (paperActualSelectedHalfCurveDot (paperStreetAugmentedFirstCurveDot ρ X swap)
        (paperStreetAugmentedHalfCurveDot ρ Y swap)
        (paperStreetCurveCoarseScaleDot r i j swap true/τ)
        (paperStreetCurveCoarseScaleDot r i j swap false/τ)) (Ioo (-R) R) M) :
    let h := fun s=>paperCentralAugmentedRepresentationDot ρ
      (generalStreetActualReserveMotionDot (paperStreetActualProductCurveDot X Y swap) r i j flip axis z t s)
    ∀ s∈Icc (0:ℝ) 1,AnalyticAt ℝ h s ∧ IsUnit (h s) ∧ paperMatrixLeftBodyDot h s∈G ∧
      ‖paperBasisAmbientCoordinateDot G b q (paperMatrixLeftBodyDot h s)‖≤
        (6*τ*M^13)*|generalStreetAxisScaleDot axis r i /
          max (generalStreetAxisScaleDot axis r i) (generalStreetAxisScaleDot axis r j)| := by
  dsimp only
  intro s hs
  let U := paperStreetAugmentedFirstCurveDot ρ X swap
  let V := paperStreetAugmentedHalfCurveDot ρ Y swap
  let δc := paperStreetCurveCoarseScaleDot r i j swap true
  let ηc := paperStreetCurveCoarseScaleDot r i j swap false
  let δf := paperStreetCurvePhysicalScaleDot r i swap true
  let ηf := paperStreetCurvePhysicalScaleDot r i swap false
  let a := if swap then !axis else axis
  let A := paperPhysicalSymmetricReserveAtomDot U V δf ηf z.2 t a flip
  let B := paperCentralAugmentedRepresentationDot ρ
    (generalStreetReserveSuffixDot (paperStreetActualProductCurveDot X Y swap) r i j flip z.1)
  have hzN : ‖z‖≤3 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
  have hz₂ : |z.2|≤3 := by rw [←Real.norm_eq_abs]; exact (norm_snd_le z).trans hzN
  have hz₁ (k : Fin 3) : |(z.1 k).1|≤3 ∧ |(z.1 k).2|≤3 := by
    have hn : ‖z.1 k‖≤3 :=
      (norm_le_pi_norm z.1 k).trans ((norm_fst_le z).trans hzN)
    constructor
    · rw [←Real.norm_eq_abs]; exact (norm_fst_le (z.1 k)).trans hn
    · rw [←Real.norm_eq_abs]; exact (norm_snd_le (z.1 k)).trans hn
  have ht₀ : |t|≤3 := by simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using ht
  have hs₀ : |s|≤1 := abs_le.mpr ⟨by linarith [hs.1],hs.2⟩
  have hδc := (paperStreetCurveCoarseScale_pos_le_dot hr i j swap true).1
  have hηc := (paperStreetCurveCoarseScale_pos_le_dot hr i j swap false).1
  have hδf : 0<δf ∧ δf≤δc := ⟨(paperStreetCurvePhysicalScale_pos_le_dot hr i swap true).1,le_max_left _ _⟩
  have hηf : 0<ηf ∧ ηf≤ηc := ⟨(paperStreetCurvePhysicalScale_pos_le_dot hr i swap false).1,le_max_left _ _⟩
  have hB := paperStreetActualFrozenSuffix_leftAdjBound_dot ρ X Y swap r hr i j flip z.1 G b q hq
    τ R M hτ hR hM hz₁ hData s
  have hData' : PaperSignedLeftAtomBoundDot G (fun _ : Bool=>b) q
      (fun i=>if i then (fun u=>U ((δc/τ)*u)) else (fun u=>V ((ηc/τ)*u))) (Ioo (-R) R) M := by
    have he : paperActualSelectedHalfCurveDot U V (δc/τ) (ηc/τ)=
        (fun i : Bool=>if i then (fun u=>U ((δc/τ)*u)) else (fun u=>V ((ηc/τ)*u))) := by
      funext i u
      cases i <;> rfl
    rw [←he]
    exact hData
  have hA := paperActualPhysicalReserveAtom_speed_radiusThree_dot G b q hq U V
    τ δc ηc δf ηf z.2 t s R M a flip hτ hδc hηc hδf hηf hR hM hz₂ ht₀ hs₀ hData'
  have hA₀ := paperActualPhysicalReserveAtom_speed_radiusThree_dot G b q hq U V
    τ δc ηc δf ηf z.2 t 0 R M a flip hτ hδc hηc hδf hηf hR hM hz₂ ht₀ (by simp) hData'
  have hAa := paperPhysicalReserveAtom_analyticAt_radiusThree_dot G b q U V
    τ δc ηc δf ηf z.2 t s R M a flip hτ hδc hηc hδf hηf hR hz₂ ht₀ hs₀ hData'
  have hSpeed := paperActualReserveShift_leftSpeed_dot G b q hq A B s
    (6*τ*M^4*(if a then ηf/ηc else δf/δc)) (M^9) hA₀.2.1 hB.1 hA.2.1
    hA.1 hA.2.2.1 hB.2.1 hA.2.2.2.2.2 hB.2.2
  have hEq := paperStreetActualReserveMotion_matrix_eq_dot ρ X Y swap axis r i j flip z t
  rw [hEq]
  have hAnalytic : AnalyticAt ℝ (fun u=>B⁻¹*(A 0)⁻¹*A u*B) s :=
    (analyticAt_const.mul hAa).mul analyticAt_const
  refine ⟨hAnalytic,?_,hSpeed.2.2.2.1,?_⟩
  · exact (congrArg IsUnit (congrFun hEq s)).mpr hSpeed.2.2.1
  have hRatio : (if a then ηf/ηc else δf/δc)=generalStreetAxisScaleDot axis r i /
      max (generalStreetAxisScaleDot axis r i) (generalStreetAxisScaleDot axis r j) :=
    paperStreetCurveFineAxis_ratio_dot r i j swap axis
  have hPos : 0≤(if a then ηf/ηc else δf/δc) := by
    split
    · exact div_nonneg hηf.1.le hηc.le
    · exact div_nonneg hδf.1.le hδc.le
  calc
    _ ≤ M^9*(6*τ*M^4*(if a then ηf/ηc else δf/δc)) := hSpeed.2.2.2.2
    _ = (6*τ*M^13)*|(if a then ηf/ηc else δf/δc)| := by rw [abs_of_nonneg hPos]; ring
    _ = _ := by rw [hRatio]

#print axioms paperSignedSymmetricAffineAtom_analyticAt_dot
#print axioms paperPhysicalReserveAtom_analyticAt_radiusThree_dot
#print axioms paperStreetActualReserveMotion_analytic_leftSpeed_dot
end Flandrin.Graph
