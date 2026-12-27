module

public import WignerSupplementOneParameterActualIntrinsicPositiveReserveProfileDot
public import WignerSupplementActualCompactAnalyticGroupWordEndpointCollarDot
public import WignerSupplementOneParameterActualIntrinsicMovingInsertionDot
public import WignerSupplementActualCanonicalAllReserveGramUniformDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Finset Matrix Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology ContDiff BigOperators Ring Matrix

/-- Scale the actual original group-curve argument without
altering any signed factor or the chronological word order. -/
theorem oneParamSignedLineWord_argument_scale_dot {G : Type*} [Group G]
    (g : ℝ→G) (δ : ℝ) (w : List (Bool×ℝ)) :
    oneParamSignedLineWordDot (fun t=>g (δ*t)) w =
      oneParamSignedLineWordDot g (w.map (fun a=>(a.1,δ*a.2))) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change oneParamSignedLineFactorDot (fun t=>g (δ*t)) a*
        oneParamSignedLineWordDot (fun t=>g (δ*t)) w =
      oneParamSignedLineFactorDot g (a.1,δ*a.2)*oneParamSignedLineWordDot g (w.map (fun a=>(a.1,δ*a.2)))
    rw [ih]
    rcases a with ⟨b,t⟩
    cases b <;> rfl

section Actual
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ))
  (g : ℝ→ℝ→G)

/-- The genuine word chart from the original compact analytic
group family, evaluated at physical argument δ·dᵢ·xᵢ. The
actual word/empty-word collar supplies analyticity at every
sample within it. No full-word differentiability is postulated. -/
theorem oneParamActualCanonicalWord_chart_analytic_dot {M : ℕ}
    (K : Set ℝ) (u : ℝ) (hu : u∈K)
    (b : Fin M→Bool) (rates x : Fin M→ℝ) {δ τ R : ℝ}
    (hδ : δ∈Icc (0:ℝ) 1) (hτ : 0<τ) (hτR : τ≤R)
    (hd : ∀ i,rates i∈Icc (0:ℝ) τ) (hx : ‖x‖≤1)
    (hCollar : ∀ u∈K,∀ y : Fin M→ℝ,‖y‖≤R →
      OneParamActualEndpointPairAtDot C
        (oneParamActualLineCoordinateWordDot g (oneParamCanonicalWordIndicesDot b))
        (oneParamActualLineCoordinateWordDot g []) (u,y)) :
    AnalyticAt ℝ (fun y=>e (C.chart (oneParamCanonicalPhysicalWordDot
      (fun t=>g u (δ*t)) b rates y))) x := by
  let L := δ • oneParamCanonicalScaleMapDot rates
  let f := fun y : Fin M→ℝ=>(u,L y)
  have hNorm : ‖L x‖≤R := by
    refine (show ‖L x‖≤τ from ?_).trans hτR
    apply (pi_norm_le_iff_of_nonneg hτ.le).mpr
    intro i
    change ‖δ*(rates i*x i)‖≤τ
    rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hδ.1,abs_of_nonneg (hd i).1]
    have hi : ‖x i‖≤1 := (norm_le_pi_norm x i).trans hx
    calc
      _ ≤ rates i*‖x i‖ := mul_le_of_le_one_left (mul_nonneg (hd i).1 (norm_nonneg _)) hδ.2
      _ ≤ rates i := mul_le_of_le_one_right (hd i).1 hi
      _ ≤ τ := (hd i).2
  have hf : AnalyticAt ℝ f x := analyticAt_const.prod (L.analyticAt x)
  have hA := (hCollar u hu (L x) hNorm).analytic_product.comp (f:=f) (x:=x) hf
  let W := oneParamCanonicalPhysicalWordDot (fun t=>g u (δ*t)) b rates
  have hW (y : Fin M→ℝ) :
      oneParamActualLineCoordinateWordDot g (oneParamCanonicalWordIndicesDot b) (f y)=W y := by
    change oneParamSignedLineWordDot (g u)
      (oneParamCoordinateWordTimesDot (oneParamCanonicalWordIndicesDot b) (L y))=
      oneParamCanonicalPhysicalWordDot (fun t=>g u (δ*t)) b rates y
    rw [oneParamCanonicalPhysicalWordDot,oneParamSignedLineWord_argument_scale_dot]
    simp only [oneParamCoordinateWordTimesDot,List.map_map,Function.comp_def]
    rfl
  have hEq : (fun z : ℝ×(Fin M→ℝ)=>C.chart
      (oneParamActualLineCoordinateWordDot g (oneParamCanonicalWordIndicesDot b) z*
        oneParamActualLineCoordinateWordDot g [] z))∘f =
      fun y=>C.chart (W y) := by
    funext y
    change C.chart (oneParamActualLineCoordinateWordDot g (oneParamCanonicalWordIndicesDot b) (f y)*1)=_
    rw [mul_one,hW]
  rw [hEq] at hA
  exact (e.toContinuousLinearMap.analyticAt (C.chart (W x))).comp (f:=fun y=>C.chart (W y)) (x:=x) hA

variable {p : ℝ}
  (A : OneParamWordBodyChartDot (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap) p
    (oneParamActualChartCoordinateBracketDot C e))
  (δ u : ℝ) (F : oneParamWordPointFrameDot A δ u) (J : ℕ→ℝ) (T r : ℝ)
  (D : OneParamActualLineHeldFrameDataDot C e g A δ u F J T r)

/-- At a literal identity sample, the true normalized full
chart derivative consists of the actual canonical right-log
columns, transported by the same held frame synthesis S.
No inverse or uniform conditioning of S is used. -/
theorem oneParamHeldFrame_actual_canonical_identity_fderiv_dot {M : ℕ}
    (K : Set ℝ) (hu : u∈K) (hδ : δ∈Icc (0:ℝ) 1)
    (b : Fin M→Bool) (rates x : Fin M→ℝ) {τ R : ℝ}
    (hτ : 0<τ) (hτR : τ≤R) (hd : ∀ i,rates i∈Icc (0:ℝ) τ)
    (hx : ‖x‖≤1) (hTime : oneParamCanonicalScaleMapDot rates x∈oneParamCoordinateWordBoxDot M r)
    (hCollar : ∀ u∈K,∀ y : Fin M→ℝ,‖y‖≤R →
      OneParamActualEndpointPairAtDot C
        (oneParamActualLineCoordinateWordDot g (oneParamCanonicalWordIndicesDot b))
        (oneParamActualLineCoordinateWordDot g []) (u,y))
    (hOne : oneParamCanonicalPhysicalWordDot (fun t=>g u (δ*t)) b rates x=1) :
    let W := oneParamCanonicalPhysicalWordDot (fun t=>g u (δ*t)) b rates
    let S := oneParamNormalizedFrameReconstructDot A δ u F
    let cols := fun i=>oneParamCanonicalNormalizedRightColumnDot D.R (fun t=>Ring.inverse (D.R t))
      (oneParamNormalizedBodyInFrameDot A δ u F) b rates x i
    AnalyticAt ℝ (fun y=>e (C.chart (W y))) x ∧
      fderiv ℝ (fun y=>e (C.chart (W y))) x=S.comp (oneParamWordColumnMapDot cols) := by
  let W := oneParamCanonicalPhysicalWordDot (fun t=>g u (δ*t)) b rates
  let H := fun y=>e (C.chart (W y))
  let S := oneParamNormalizedFrameReconstructDot A δ u F
  let cols := fun i=>oneParamCanonicalNormalizedRightColumnDot D.R (fun t=>Ring.inverse (D.R t))
    (oneParamNormalizedBodyInFrameDot A δ u F) b rates x i
  have hA : AnalyticAt ℝ H x :=
    oneParamActualCanonicalWord_chart_analytic_dot C e g K u hu b rates x hδ hτ hτR hd hx hCollar
  have hColumn (i : Fin M) : fderiv ℝ H x (Pi.single i (1:ℝ))=S (cols i) := by
    let Y := fun z : ℝ=>x+z • (Pi.single i (1:ℝ) : Fin M→ℝ)
    have hY₀ : Y 0=x := by simp [Y]
    have hY : HasDerivAt Y (Pi.single i (1:ℝ)) 0 := by
      simpa only [Y,id,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const
        (Pi.single i (1:ℝ) : Fin M→ℝ)).const_add x
    have hD := hA.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hY hY₀.symm
    have hRaw := oneParamHeldFrame_actual_canonical_word_rightColumn_dot C e g A δ u F J T r D b rates x hTime i
    change HasDerivAt (fun z : ℝ=>C.chart (W (Y z)*(W x)⁻¹)) (e.symm (S (cols i))) 0 at hRaw
    have he := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hRaw
    have hEq : e.toContinuousLinearMap ∘ (fun z : ℝ=>C.chart (W (Y z)*(W x)⁻¹))=H∘Y := by
      funext z
      change e (C.chart (W (Y z)*(W x)⁻¹))=e (C.chart (W (Y z)))
      change W x=1 at hOne
      rw [hOne,inv_one,mul_one]
    rw [hEq] at he
    have he' : HasDerivAt (H∘Y) (S (cols i)) 0 := by
      change HasDerivAt (H∘Y) (e (e.symm (S (cols i)))) 0 at he
      simpa only [e.apply_symm_apply] using he
    exact hD.unique he'
  refine ⟨hA,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  have hv : ∑ i : Fin M,v i • Pi.single i (1:ℝ)=v := by
    simpa only [Pi.basisFun_apply,Pi.basisFun_repr] using (Pi.basisFun ℝ (Fin M)).sum_repr v
  change fderiv ℝ H x v=(S.comp (oneParamWordColumnMapDot cols)) v
  rw [←hv]
  simp only [map_sum,map_smul,ContinuousLinearMap.comp_apply,oneParamWordColumnMap_single_dot,hColumn]

/-- The true sampled common reserve profile and its individual
affine sampled directions are inside the physical unit cube,
and the actual normalized times are inside the held field
collar. These are direct consequences of the same mesh cap. -/
theorem oneParamIntrinsicReserveSample_bounds_dot {d N n : ℕ}
    (h τ ρ r : ℝ) (hh : 0<h) (hτ : 0<τ) (hτr : τ<r)
    (hρ : ρ∈Icc (0:ℝ) 1) (hhτ : h*((N+1:ℕ):ℝ)≤τ) (flip : Bool) :
    let L := sampledCommonLiteralLettersDot (d:=d) (N:=N) h
    let x := oneParamIntrinsicReserveProfileDot n τ flip L 0
    let D := oneParamIntrinsicReserveProfileDirectionDot n τ flip L
    let rates := oneParamIntrinsicReserveRatesDot n τ ρ
    ‖x‖≤1 ∧ (∀ k,‖D k‖≤1) ∧
      oneParamCanonicalScaleMapDot rates x∈oneParamCoordinateWordBoxDot (n*4) r := by
  dsimp only
  let L := sampledCommonLiteralLettersDot (d:=d) (N:=N) h
  let x := oneParamIntrinsicReserveProfileDot n τ flip L 0
  let D := oneParamIntrinsicReserveProfileDirectionDot n τ flip L
  let rates := oneParamIntrinsicReserveRatesDot n τ ρ
  have hBase : ∀ l∈L,|l.base|≤τ :=
    fun l hl=>(sampled_common_literal_base_slope_bound_dot h hh.le l hl).1.trans hhτ
  have hDir : ∀ k,‖D k‖≤1 := by
    intro k
    exact oneParamIntrinsicReserveProfileDirection_norm_dot n hτ flip L k
      (fun l hl=>((sampled_common_literal_base_slope_bound_dot h hh.le l hl).2 k).trans hhτ)
  have hx : ‖x‖≤1 := oneParamIntrinsicReserveProfile_norm_dot n hτ flip L hBase
  have hTime : oneParamCanonicalScaleMapDot rates x∈oneParamCoordinateWordBoxDot (n*4) r := by
    intro i
    change rates i*x i∈Ioo (-r) r
    apply abs_lt.mp
    rw [abs_mul,abs_of_nonneg (oneParamIntrinsicReserveRates_nonneg_le_dot n hτ hρ i).1]
    have hi : |x i|≤1 := by rw [←Real.norm_eq_abs]; exact (norm_le_pi_norm x i).trans hx
    exact ((mul_le_of_le_one_right (oneParamIntrinsicReserveRates_nonneg_le_dot n hτ hρ i).1 hi).trans
      (oneParamIntrinsicReserveRates_nonneg_le_dot n hτ hρ i).2).trans_lt hτr
  exact ⟨hx,hDir,hTime⟩

/-- For the actual intrinsic curve, all literal sampled orbit
columns simultaneously factor through the physical full canonical
right-log matrix, with a real matrix of coefficients bounded
entrywise by one. The full chart derivative used here is derived
from the original analytic word collar and the actual identity
loop sample, and not supplied as a rank hypothesis. -/
theorem oneParamHeldFrame_actual_positive_reserve_sample_factor_dot {N n : ℕ}
    (K : Set ℝ) (hu : u∈K) (hIdentity : g u 0=1)
    (hδ : δ∈Icc (0:ℝ) 1) (h τ ρ R : ℝ) (hh : 0<h) (hτ : 0<τ)
    (hτr : τ<r) (hτR : τ≤R) (hρ : ρ∈Icc (0:ℝ) 1)
    (hhr : h*((N+1:ℕ):ℝ)≤r/2) (hhτ : h*((N+1:ℕ):ℝ)≤τ) (flip : Bool)
    (hlen : (sampledCommonLiteralLettersDot (d:=oneParamWordPointRankDot A δ u) (N:=N) h).length≤n)
    (hCollar : ∀ u∈K,∀ y : Fin (n*4)→ℝ,‖y‖≤R →
      OneParamActualEndpointPairAtDot C
        (oneParamActualLineCoordinateWordDot g (oneParamCanonicalWordIndicesDot
          (oneParamIntrinsicReserveSignsDot n flip)))
        (oneParamActualLineCoordinateWordDot g []) (u,y)) :
    let d := oneParamWordPointRankDot A δ u
    let g₀ := fun t=>g u (δ*t)
    let U := fun t=>Ring.inverse (D.R t)
    let v := oneParamNormalizedBodyInFrameDot A δ u F
    let a := actualAxisSampleArrayDot (N:=N) (fun _ : Bool=>U) (fun _ : Bool=>fun t=>t • v t) h
    let L := sampledCommonLiteralLettersDot (d:=d) (N:=N) h
    let x := oneParamIntrinsicReserveProfileDot n τ flip L 0
    let dirs := oneParamIntrinsicReserveProfileDirectionDot n τ flip L
    let b := oneParamIntrinsicReserveSignsDot n flip
    let rates := oneParamIntrinsicReserveRatesDot n τ ρ
    let W := oneParamCanonicalPhysicalWordDot g₀ b rates
    let M : Matrix (Fin d) (Fin (n*4)) ℝ := fun i j=>
      oneParamCanonicalNormalizedRightColumnDot D.R U v b rates x j i
    let B : Matrix (Fin (n*4)) (PureAxisColumnDot d N) ℝ := fun i k=>dirs k i
    W x=1 ∧ ‖x‖≤1 ∧ (∀ k,‖dirs k‖≤1) ∧
      oneParamCanonicalScaleMapDot rates x∈oneParamCoordinateWordBoxDot (n*4) r ∧
      (∀ k,M *ᵥ dirs k=sampledOrbitColumnDot a k) ∧
      M*B=sampledOrbitMatrixDot a := by
  dsimp only
  let d := oneParamWordPointRankDot A δ u
  let g₀ := fun t=>g u (δ*t)
  let U := fun t=>Ring.inverse (D.R t)
  let v := oneParamNormalizedBodyInFrameDot A δ u F
  let a := actualAxisSampleArrayDot (N:=N) (fun _ : Bool=>U) (fun _ : Bool=>fun t=>t • v t) h
  let L := sampledCommonLiteralLettersDot (d:=d) (N:=N) h
  let x := oneParamIntrinsicReserveProfileDot n τ flip L 0
  let dirs := oneParamIntrinsicReserveProfileDirectionDot n τ flip L
  let b := oneParamIntrinsicReserveSignsDot n flip
  let rates := oneParamIntrinsicReserveRatesDot n τ ρ
  let W := oneParamCanonicalPhysicalWordDot g₀ b rates
  let M : Matrix (Fin d) (Fin (n*4)) ℝ := fun i j=>
    oneParamCanonicalNormalizedRightColumnDot D.R U v b rates x j i
  let B : Matrix (Fin (n*4)) (PureAxisColumnDot d N) ℝ := fun i k=>dirs k i
  let S := oneParamNormalizedFrameReconstructDot A δ u F
  let cols := fun i=>oneParamCanonicalNormalizedRightColumnDot D.R U v b rates x i
  let H := fun y=>e (C.chart (W y))
  have hg₀ : g₀ 0=1 := by simpa [g₀] using hIdentity
  obtain ⟨hx,hDir,hTime⟩ := oneParamIntrinsicReserveSample_bounds_dot (d:=d) (N:=N) (n:=n)
    h τ ρ r hh hτ hτr hρ hhτ flip
  have hOne : W x=1 := by
    change oneParamCanonicalPhysicalWordDot g₀ b rates
      (oneParamIntrinsicReserveProfileDot n τ flip L 0)=1
    rw [oneParamIntrinsicReserveProfile_word_eq_dot g₀ hg₀ n hτ ρ flip L hlen]
    exact oneParamIntrinsicCommonLiteralWord_zero_dot g₀ h
  have hd : ∀ i,rates i∈Icc (0:ℝ) τ := fun i=>oneParamIntrinsicReserveRates_nonneg_le_dot n hτ hρ i
  obtain ⟨hA,hF⟩ := oneParamHeldFrame_actual_canonical_identity_fderiv_dot C e g A δ u F J T r D
    K hu hδ b rates x hτ hτR hd hx hTime hCollar hOne
  have hMap (z : Fin (n*4)→ℝ) : M *ᵥ z=oneParamWordColumnMapDot cols z := by
    funext i
    rw [Matrix.mulVec_apply_eq_sum,oneParamWordColumnMap_apply_dot]
    simp only [M,cols,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro k _
    exact mul_comm _ _
  have hColumn (k : PureAxisColumnDot d N) : M *ᵥ dirs k=sampledOrbitColumnDot a k := by
    let Y := fun z : ℝ=>x+z • dirs k
    have hY₀ : Y 0=x := by simp [Y]
    have hY : HasDerivAt Y (dirs k) 0 := by
      simpa only [Y,id,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (dirs k)).const_add x
    have hD := hA.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hY hY₀.symm
    have hEq : H∘Y=fun z : ℝ=>e (C.chart (oneParamIntrinsicSampleColumnLoopDot g₀ h k z)) := by
      funext z
      change e (C.chart (W (x+z • dirs k)))=_
      rw [show x+z • dirs k=oneParamIntrinsicReserveProfileDot n τ flip L
          (z • (Pi.single k (1:ℝ) : PureAxisColumnDot d N→ℝ)) from
        (oneParamIntrinsicReserveProfile_axis_dot n τ flip L k z).symm]
      change e (C.chart (oneParamCanonicalPhysicalWordDot g₀ b rates
        (oneParamIntrinsicReserveProfileDot n τ flip L (z • (Pi.single k (1:ℝ) : PureAxisColumnDot d N→ℝ)))))=_
      rw [oneParamIntrinsicReserveProfile_word_eq_dot g₀ hg₀ n hτ ρ flip L hlen]
      rw [oneParamIntrinsicCommonLiteralWord_axis_dot g₀ h k z]
    rw [hEq] at hD
    have hLoop := (oneParamHeldFrame_actual_sample_identity_loop_column_dot C e g A δ u F J T r D h hh hhr k).2
    have hDeriv := hD.unique hLoop
    change fderiv ℝ H x (dirs k)=S (sampledOrbitColumnDot a k) at hDeriv
    have hF' : fderiv ℝ H x=S.comp (oneParamWordColumnMapDot cols) := hF
    rw [hF',ContinuousLinearMap.comp_apply,←hMap] at hDeriv
    exact oneParamNormalizedFrameReconstruct_injective_dot A δ u F hDeriv
  refine ⟨hOne,hx,hDir,hTime,hColumn,?_⟩
  ext i k
  have hc := congrFun (hColumn k) i
  change (∑ j : Fin (n*4),M i j*dirs k j)=sampledOrbitColumnDot a k i
  simpa only [Matrix.mulVec_apply_eq_sum] using hc

end Actual

#print axioms oneParamSignedLineWord_argument_scale_dot
#print axioms oneParamActualCanonicalWord_chart_analytic_dot
#print axioms oneParamHeldFrame_actual_canonical_identity_fderiv_dot
#print axioms oneParamIntrinsicReserveSample_bounds_dot
#print axioms oneParamHeldFrame_actual_positive_reserve_sample_factor_dot

end Wigner.Supplement51.Parametric
