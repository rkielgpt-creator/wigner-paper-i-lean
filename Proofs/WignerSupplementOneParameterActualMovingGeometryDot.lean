module
public import WignerSupplementActualReserveEndpointPhysicalCollarDot
public import WignerSupplementOneParameterActualCanonicalScaledMatrixJetsDot
public import WignerSupplementOneParameterActualIntrinsicMovingInsertionDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Metric Wigner.SupplementPV
open scoped Topology ContDiff BigOperators Ring Matrix Matrix.Norms.Operator

/-- Strengthen the previous exact physical-leaf bound to cover
the radius-three test cube and its radius-four open enlargement.
All physical clocks and the genuine reserve/word expression
remain unchanged. -/
theorem oneParamMovingPhysicalLeafTimes_norm_le_four_dot {L N : ℕ} (δ ρ t τ : ℝ)
    (hτ : 0≤τ) (hδ : δ∈Icc (0:ℝ) 1) (ht : |ρ*t|≤τ)
    (yB : Fin L→ℝ) (hyB : ‖yB‖≤τ) (d : Fin N→ℝ) (hd : ∀ i,d i∈Icc (0:ℝ) τ)
    (s : ℝ) (hs : |s|≤4) (x : Fin N→ℝ) (hx : ‖x‖≤4) :
    ‖oneParamMovingPhysicalLeafTimesDot δ ρ t yB d s x‖≤4*τ := by
  have hFine : |ρ*(s*t)|≤4*τ := by
    rw [show ρ*(s*t)=s*(ρ*t) by ring,abs_mul]
    exact mul_le_mul hs ht (abs_nonneg _) (by norm_num)
  have hA : ‖δ*(ρ*(s*t))‖≤4*τ := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hδ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hδ.2).trans hFine
  have hB : ‖(fun i=>δ*yB i : Fin L→ℝ)‖≤4*τ := by
    change ‖δ • yB‖≤4*τ
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hδ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hδ.2).trans (hyB.trans (by linarith))
  have hW : ‖(fun i=>δ*(d i*x i) : Fin N→ℝ)‖≤4*τ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    calc
      ‖δ*(d i*x i)‖=δ*(d i*‖x i‖) := by rw [norm_mul,norm_mul,Real.norm_eq_abs,abs_of_nonneg hδ.1,
        Real.norm_eq_abs,abs_of_nonneg (hd i).1]
      _≤d i*‖x i‖ := mul_le_of_le_one_left (mul_nonneg (hd i).1 (norm_nonneg _)) hδ.2
      _≤τ*4 := mul_le_mul (hd i).2 ((norm_le_pi_norm x i).trans hx) (norm_nonneg _) hτ
      _=4*τ := mul_comm _ _
  change max (max ‖(0:ℝ)‖ ‖δ*(ρ*(s*t))‖)
      (max ‖(fun i=>δ*yB i : Fin L→ℝ)‖ ‖(fun i=>δ*(d i*x i) : Fin N→ℝ)‖)≤4*τ
  rw [norm_zero]
  exact max_le (max_le (by positivity) hA) (max_le hB hW)


section Moving
variable {G E X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  (C : PaperLocalAnalyticGroupChartDot G E) (g : X→ℝ→G)

/-- Discharge actual local chart, insertion, and whole endpoint
analyticity for the true reserve motion and true inner word,
on the open enlargement of the actual time×coordinate cube.
The compact collar is from the literal word family above, and
the true leaf interpolation is the analytic pullback; no
faithful representation or artificial chart extension is used. -/
theorem oneParamActualReserveEndpoint_pairAt_four_dot {L N : ℕ} {K : Set X}
    {R : ℝ}
    (hCollar : ∀ u∈K,∀ y : OneParamReservePhysicalLeafTimesDot L N,‖y‖≤R→
      ∀ (b : Bool) (bB : Fin L→Bool) (bW : Fin N→Bool),
      OneParamActualEndpointPairAtDot C (oneParamReserveMotionWordExprDot g b bB)
        (oneParamReserveInnerWordExprDot g bW) (u,y))
    (u : X) (hu : u∈K) (δ ρ t τ : ℝ) (hτ : 0≤τ) (hδ : δ∈Icc (0:ℝ) 1)
    (hR : 4*τ≤R) (ht : |ρ*t|≤τ)
    (yB : Fin L→ℝ) (hyB : ‖yB‖≤τ) (d : Fin N→ℝ) (hd : ∀ i,d i∈Icc (0:ℝ) τ)
    (b : Bool) (bB : Fin L→Bool) (bW : Fin N→Bool)
    (s : ℝ) (hs : |s|≤4) (x : Fin N→ℝ) (hx : ‖x‖≤4) :
    let h := fun q : ℝ=>g u (δ*q)
    let B := oneParamSignedLineWordDot h (oneParamCoordinateWordTimesDot (oneParamCanonicalWordIndicesDot bB) yB)
    let a := fun y : ℝ=>oneParamSignedLineFactorDot h (b,ρ*y)
    let M := oneParamActualReserveMotionDot a B t
    let W := oneParamCanonicalPhysicalWordDot h bW d
    OneParamActualEndpointPairAtDot C (fun z : ℝ×(Fin N→ℝ)=>M z.1) (fun z=>W z.2) (s,x) := by
  let f := fun z : ℝ×(Fin N→ℝ)=>
    (u,oneParamMovingPhysicalLeafTimesDot δ ρ t yB d z.1 z.2)
  let h := fun q : ℝ=>g u (δ*q)
  let B := oneParamSignedLineWordDot h (oneParamCoordinateWordTimesDot (oneParamCanonicalWordIndicesDot bB) yB)
  let a := fun y : ℝ=>oneParamSignedLineFactorDot h (b,ρ*y)
  let M := oneParamActualReserveMotionDot a B t
  let W := oneParamCanonicalPhysicalWordDot h bW d
  have hf : AnalyticAt ℝ f (s,x) := analyticAt_const.prod
    (oneParamMovingPhysicalLeafTimes_analytic_dot δ ρ t yB d (s,x))
  have hNorm := (oneParamMovingPhysicalLeafTimes_norm_le_four_dot δ ρ t τ hτ hδ ht yB hyB d hd s hs x hx).trans hR
  have hData := hCollar u hu _ hNorm b bB bW
  have hPair := oneParamActualEndpointPairAt_comp_dot C (f:=f) (y:=(s,x)) hData hf
  have hM : oneParamReserveMotionWordExprDot g b bB ∘ f =
      fun z : ℝ×(Fin N→ℝ)=>M z.1 := by
    funext z
    exact oneParamReserveMotionWord_physical_dot g u δ ρ t yB d b bB z.1 z.2
  have hW : oneParamReserveInnerWordExprDot g bW ∘ f =
      fun z : ℝ×(Fin N→ℝ)=>W z.2 := by
    funext z
    exact oneParamReserveInnerWord_physical_dot g u δ ρ t yB d bW z.1 z.2
  rw [hM,hW] at hPair
  exact hPair

end Moving


/-- The true compact reserve-time × independent-coordinate cube
and its fixed open enlargement. All actual physical clocks are
chosen smaller than the common actual chart and frame collars. -/
def oneParamActualMovingCompactDomainDot (N : ℕ) : Set (ℝ×(Fin N→ℝ)) :=
  Icc (0:ℝ) 1 ×ˢ closedBall (0:Fin N→ℝ) 3

def oneParamActualMovingOpenDomainDot (N : ℕ) : Set (ℝ×(Fin N→ℝ)) :=
  Ioo (-2:ℝ) 2 ×ˢ ball (0:Fin N→ℝ) 4

theorem oneParamActualMovingDomain_collar_dot (N : ℕ) :
    IsCompact (oneParamActualMovingCompactDomainDot N) ∧
      IsOpen (oneParamActualMovingOpenDomainDot N) ∧
      oneParamActualMovingCompactDomainDot N⊆oneParamActualMovingOpenDomainDot N := by
  refine ⟨isCompact_Icc.prod (isCompact_closedBall _ _),isOpen_Ioo.prod isOpen_ball,?_⟩
  intro z hz
  change z.1∈Icc (0:ℝ) 1 ∧ z.2∈closedBall (0:Fin N→ℝ) 3 at hz
  refine ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,?_⟩
  exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz.2).trans_lt (by norm_num))

/-- The actual common normalized clock for held-frame radius r
and physical chart radius R. Both word lengths are already
fixed before R and this clock are chosen; a sampled mesh can
then be chosen smaller than this *same* positive clock. -/
def oneParamActualMovingClockDot (r R : ℝ) : ℝ := min 1 (min (r/8) (R/8))

theorem oneParamActualMovingClock_bounds_dot {r R : ℝ} (hr : 0<r) (hR : 0<R) :
    0<oneParamActualMovingClockDot r R ∧ oneParamActualMovingClockDot r R≤1 ∧
      4*oneParamActualMovingClockDot r R<r ∧ 4*oneParamActualMovingClockDot r R≤R := by
  let τ := oneParamActualMovingClockDot r R
  have h1 : τ≤1 := min_le_left _ _
  have h2 : τ≤r/8 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : τ≤R/8 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨lt_min zero_lt_one (lt_min (by positivity) (by positivity)),h1,by linarith,by linarith⟩

/-- Exact coordinate expression for the normalized reserve left
body, using the actual coarse frame and inverse suffix product.
This is the same velocity as in the true group derivative, not
a new differential or a free bounded vector. -/
def oneParamNormalizedReserveVelocityDot {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R U : ℝ→F→L[ℝ]F) (v : ℝ→F) (suf : List (Bool×ℝ))
    (b : Bool) (ρ t s : ℝ) : F :=
  let τ := ρ*(s*t)
  let vb := if b then v τ else -(R τ (v τ))
  oneParamSignedOperatorWordDot R U (oneParamSignedWordInverseDot suf) ((ρ*t) • vb)

section Actual
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ))
  (g : ℝ→ℝ→G) {p : ℝ}
  (A : OneParamWordBodyChartDot (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap) p
    (oneParamActualChartCoordinateBracketDot C e))
  (δ u : ℝ) (F : oneParamWordPointFrameDot A δ u) (J : ℕ→ℝ) (T r : ℝ)

/-- The actual matrix-free moving endpoint geometry on the same
held coarse frame. All physical fields are constructed:
literal reserve motion M, literal finite signed inner word W,
true normalized reserve left body's small velocity, actual
canonical normalized right-log columns, and the shared true
insertion tangent map V. A compact C¹ extension preserves the
actual endpoint and all germ derivatives; the true chart inverse
is a continuous decoder on the actual compact image.

This is the exact geometric realization form of the moving
translation receiver, with no ambient inverse condition number,
no assumed global faithful representation, and no additional
rank or quantitative sublevel hypothesis. The separately proved
sampled rank and quantitative threshold can now use the very
same canonical matrix and held frame. -/
theorem oneParamHeldFrame_actual_moving_geometry_dot
    (D : OneParamActualLineHeldFrameDataDot C e g A δ u F J T r)
    {L N : ℕ} {K : Set ℝ} (hu : u∈K) {R₀ : ℝ}
    (hCollar : ∀ q∈K,∀ y : OneParamReservePhysicalLeafTimesDot L N,‖y‖≤R₀→
      ∀ (b : Bool) (bB : Fin L→Bool) (bW : Fin N→Bool),
      OneParamActualEndpointPairAtDot C (oneParamReserveMotionWordExprDot g b bB)
        (oneParamReserveInnerWordExprDot g bW) (q,y))
    (τ ρ t : ℝ) (hτ : 0<τ) (hτ1 : τ≤1) (hτr : 4*τ<r) (hτR : 4*τ≤R₀)
    (hρ : 0≤ρ) (ht : |ρ*t|≤τ)
    (yB : Fin L→ℝ) (hyB : ‖yB‖≤τ) (d : Fin N→ℝ) (hd : ∀ i,d i∈Icc (0:ℝ) τ)
    (b : Bool) (bB : Fin L→Bool) (bW : Fin N→Bool) :
    let h := fun q : ℝ=>g u (δ*q)
    let suf := oneParamCoordinateWordTimesDot (oneParamCanonicalWordIndicesDot bB) yB
    let B := oneParamSignedLineWordDot h suf
    let a := fun y : ℝ=>oneParamSignedLineFactorDot h (b,ρ*y)
    let M := oneParamActualReserveMotionDot a B t
    let W := oneParamCanonicalPhysicalWordDot h bW d
    let R := D.R
    let U := fun q=>Ring.inverse (R q)
    let v := oneParamNormalizedBodyInFrameDot A δ u F
    let S := oneParamNormalizedFrameReconstructDot A δ u F
    let cols := fun x i=>oneParamCanonicalNormalizedRightColumnDot R U v bW d x i
    let Wmat := oneParamCanonicalNormalizedRightMatrixDot R U v bW d
    let vel := oneParamNormalizedReserveVelocityDot R U v suf b ρ t
    let V := fun s x=>oneParamActualMovingChartVDot C e S (M s) (W x)
    let K₀ := oneParamActualMovingCompactDomainDot N
    let Kjet := oneParamODEJetEnvelopeDot (fun n : ℕ=>(m:ℝ)^2*J 0*J n)
    let Bjet := fun n=>max (J n) (oneParamWordJetProductMajorDot Kjet J n)
    let cap := fun n=>∑ l∈Finset.range (N+1),oneParamWordJetProductMajorDot
      (oneParamCoordinateWordJetMajorDot Kjet l) (oneParamWordJetProductMajorDot Kjet Bjet) n
    (∀ n,0≤cap n) ∧ ContDiffOn ℝ ∞ Wmat (ball (0:Fin N→ℝ) 4) ∧
    (∀ n x,x∈ball (0:Fin N→ℝ) 4→∀ a i,‖iteratedFDeriv ℝ n (fun y=>Wmat y a i) x‖≤cap n) ∧
    ∃ Q : ℝ→(Fin N→ℝ)→E,ContDiff ℝ 1 (Function.uncurry Q) ∧
      M 0=1 ∧
      (∀ s∈Icc (0:ℝ) 1,‖vel s‖≤(2:ℝ)^L*(ρ*|t| *(2*J 0))) ∧
      (∀ z∈K₀,Q z.1 z.2=C.chart (M z.1*W z.2)) ∧
      IsCompact ((Function.uncurry Q) '' K₀) ∧
      ContinuousOn C.chart.symm ((Function.uncurry Q) '' K₀) ∧
      (∀ z∈K₀,C.chart.symm (Q z.1 z.2)=M z.1*W z.2) ∧
      ∀ s∈Icc (0:ℝ) 1,∀ x∈closedBall (0:Fin N→ℝ) 3,
        HasDerivAt (fun y : ℝ=>Q y x) (V s x (vel s)) s ∧
        fderiv ℝ (Q s) x=(V s x).comp (oneParamWordColumnMapDot (cols x)) ∧
        ∀ i : Fin N,fderiv ℝ (Q s) x (Pi.single i (1:ℝ))=
          V s x (Wmat x *ᵥ Pi.single i (1:ℝ)) := by
  let h := fun q : ℝ=>g u (δ*q)
  let suf := oneParamCoordinateWordTimesDot (oneParamCanonicalWordIndicesDot bB) yB
  let B := oneParamSignedLineWordDot h suf
  let a := fun y : ℝ=>oneParamSignedLineFactorDot h (b,ρ*y)
  let M := oneParamActualReserveMotionDot a B t
  let W := oneParamCanonicalPhysicalWordDot h bW d
  let R := D.R
  let U := fun q=>Ring.inverse (R q)
  let v := oneParamNormalizedBodyInFrameDot A δ u F
  let S := oneParamNormalizedFrameReconstructDot A δ u F
  let cols := fun x i=>oneParamCanonicalNormalizedRightColumnDot R U v bW d x i
  let Wmat := oneParamCanonicalNormalizedRightMatrixDot R U v bW d
  let vel := oneParamNormalizedReserveVelocityDot R U v suf b ρ t
  let V := fun s x=>oneParamActualMovingChartVDot C e S (M s) (W x)
  let K₀ := oneParamActualMovingCompactDomainDot N
  let U₀ := oneParamActualMovingOpenDomainDot N
  let Q₀ := fun z : ℝ×(Fin N→ℝ)=>C.chart (M z.1*W z.2)
  let f := fun z : ℝ×(Fin N→ℝ)=>M z.1*W z.2
  have hK := oneParamActualMovingDomain_collar_dot N
  have hd1 (i : Fin N) : d i∈Icc (0:ℝ) 1 := ⟨(hd i).1,(hd i).2.trans hτ1⟩
  have hScaled (x : Fin N→ℝ) (hx : ‖x‖≤4) :
      oneParamCanonicalScaleMapDot d x∈oneParamCoordinateWordBoxDot N r := by
    intro i
    apply abs_lt.mp
    rw [oneParamCanonicalScaleMap_apply_dot,abs_mul,abs_of_nonneg (hd i).1,←Real.norm_eq_abs (x i)]
    have h := mul_le_mul (hd i).2 ((norm_le_pi_norm x i).trans hx) (norm_nonneg _) hτ.le
    exact h.trans_lt (by linarith)
  have hScaledOpen : ball (0:Fin N→ℝ) 4⊆
      (oneParamCanonicalScaleMapDot d) ⁻¹' oneParamCoordinateWordBoxDot N r := by
    intro x hx
    have hx' := Metric.mem_ball.mp hx
    rw [dist_zero_right] at hx'
    exact hScaled x hx'.le
  obtain ⟨hCap,hWSmooth,hWJet⟩ := oneParamHeldFrame_actual_canonical_rightMatrix_jets_dot
    C e g A δ u F J T r D bW d hd1
  refine ⟨hCap,hWSmooth.mono hScaledOpen,fun n x hx=>hWJet n x (hScaledOpen hx),?_⟩
  have hSuf : ∀ a∈suf,a.2∈Ioo (-r) r := by
    have hY : yB∈oneParamCoordinateWordBoxDot L r := by
      intro j
      apply abs_lt.mp
      rw [←Real.norm_eq_abs]
      exact ((norm_le_pi_norm yB j).trans hyB).trans_lt (by linarith)
    exact oneParamCoordinateWordTimes_mem_dot _ yB hY
  have hτClock (s : ℝ) (hs : |s|≤2) : ρ*(s*t)∈Ioo (-r) r := by
    apply abs_lt.mp
    rw [show ρ*(s*t)=s*(ρ*t) by ring,abs_mul]
    exact (mul_le_mul hs ht (abs_nonneg _) (by norm_num)).trans_lt (by linarith)
  have hTime₀ : |(0:ℝ)|≤2 := by norm_num
  have hRes0 := oneParamHeldFrame_actual_reserve_motion_body_dot C e g A δ u F J T r D
    suf hSuf b ρ t 0 hρ (hτClock 0 hTime₀)
  have hM : Continuous M := hRes0.1
  have hM₀ : M 0=1 := hRes0.2.1
  have hW : Continuous W := oneParamCanonicalPhysicalWord_continuous_dot h D.continuous_line bW d
  have hf : Continuous f := (hM.comp continuous_fst).mul (hW.comp continuous_snd)
  have hLocal (z : ℝ×(Fin N→ℝ)) (hz : z∈U₀) :
      OneParamActualEndpointPairAtDot C (fun y : ℝ×(Fin N→ℝ)=>M y.1) (fun y=>W y.2) z := by
    change z.1∈Ioo (-2:ℝ) 2 ∧ z.2∈ball (0:Fin N→ℝ) 4 at hz
    have hs : |z.1|≤4 := (abs_lt.mpr hz.1).le.trans (by norm_num)
    have hx : ‖z.2‖≤4 := by
      have hx' := Metric.mem_ball.mp hz.2
      rw [dist_zero_right] at hx'
      exact hx'.le
    exact oneParamActualReserveEndpoint_pairAt_four_dot C g hCollar u hu δ ρ t τ hτ.le
      D.scale_mem hτR ht yB hyB d hd b bB bW z.1 hs z.2 hx
  have hSrc (z : ℝ×(Fin N→ℝ)) (hz : z∈K₀) : f z∈C.chart.source :=
    (hLocal z (hK.2.2 hz)).source_product
  have hAnal (z : ℝ×(Fin N→ℝ)) (hz : z∈U₀) : AnalyticAt ℝ Q₀ z :=
    (hLocal z hz).analytic_product
  obtain ⟨Q',hQ',hGerm,_,hComp,_,hDec,hDecode⟩ :=
    oneParamActualChart_compact_endpoint_extension_dot C K₀ U₀ hK.1 hK.2.1 hK.2.2 f
      hf.continuousOn hSrc hAnal
  let Q := fun s x=>Q' (s,x)
  have hEq (z : ℝ×(Fin N→ℝ)) (hz : z∈K₀) : Q' z=Q₀ z := (hGerm z hz).self_of_nhds
  have hVelNorm (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ‖vel s‖≤(2:ℝ)^L*(ρ*|t| *(2*J 0)) := by
    have hs' : |s|≤2 := abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have hRes := oneParamHeldFrame_actual_reserve_motion_body_dot C e g A δ u F J T r D
      suf hSuf b ρ t s hρ (hτClock s hs')
    have hLength : suf.length=L := by simp [suf,oneParamCoordinateWordTimesDot,oneParamCanonicalWordIndicesDot]
    have hVel := hRes.2.2.2.2
    rw [hLength] at hVel
    exact hVel
  refine ⟨Q,hQ',hM₀,hVelNorm,hEq,hComp,hDec,hDecode,?_⟩
  intro s hs x hx
  have hz : (s,x)∈K₀ := ⟨hs,hx⟩
  have hzu : (s,x)∈U₀ := hK.2.2 hz
  have hLocal' := hLocal (s,x) hzu
  have hIns : DifferentiableAt ℝ (oneParamActualInsertChartDot C (M s) (W x)) 0 :=
    hLocal'.insertion_analytic.differentiableAt
  have hQx : DifferentiableAt ℝ (Q₀ ∘ (fun y : Fin N→ℝ=>(s,y))) x :=
    (hLocal'.analytic_product.comp (f:=fun y : Fin N→ℝ=>(s,y)) (x:=x) (analyticAt_const.prod analyticAt_id)).differentiableAt
  have hs' : |s|≤2 := abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hx' : ‖x‖≤3 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx
  have hd' := hScaled x (hx'.trans (by norm_num))
  have hRes := oneParamHeldFrame_actual_reserve_motion_body_dot C e g A δ u F J T r D
    suf hSuf b ρ t s hρ (hτClock s hs')
  have hLeft : HasDerivAt (fun z : ℝ=>C.chart ((M s)⁻¹*M (s+z))) (e.symm (S (vel s))) 0 := by
    have hCoord := congrArg e.symm hRes.2.2.2.1
    rw [e.symm_apply_apply] at hCoord
    change _=e.symm (S (vel s)) at hCoord
    rw [←hCoord]
    exact hRes.2.2.1
  have hRight (i : Fin N) : HasDerivAt (fun z : ℝ=>C.chart (W (x+z • Pi.single i (1:ℝ))*(W x)⁻¹))
      (e.symm (S (cols x i))) 0 :=
    oneParamHeldFrame_actual_canonical_word_rightColumn_dot C e g A δ u F J T r D bW d x hd' i
  obtain ⟨hTime,hSpace⟩ := oneParamActualMovingEndpoint_differentials_dot C e M W s x S (vel s) (cols x)
    (e.symm (S (vel s))) (fun i=>e.symm (S (cols x i))) hIns hM.continuousAt hW.continuousAt hQx
    hLeft hRight (e.apply_symm_apply _) (fun i=>e.apply_symm_apply _)
  have hTs : Tendsto (fun y : ℝ=>(y,x)) (𝓝 s) (𝓝 (s,x)) :=
    (show AnalyticAt ℝ (fun y : ℝ=>(y,x)) s from analyticAt_id.prod analyticAt_const).continuousAt.tendsto
  have hTx : Tendsto (fun y : Fin N→ℝ=>(s,y)) (𝓝 x) (𝓝 (s,x)) :=
    (show AnalyticAt ℝ (fun y : Fin N→ℝ=>(s,y)) x from analyticAt_const.prod analyticAt_id).continuousAt.tendsto
  have heTime : (fun y=>Q y x)=ᶠ[𝓝 s] (fun y=>C.chart (M y*W x)) :=
    (hGerm (s,x) hz).comp_tendsto hTs
  have heSpace : Q s=ᶠ[𝓝 x] (fun y=>C.chart (M s*W y)) :=
    (hGerm (s,x) hz).comp_tendsto hTx
  have hD : fderiv ℝ (Q s) x=(V s x).comp (oneParamWordColumnMapDot (cols x)) :=
    heSpace.fderiv_eq.trans hSpace
  refine ⟨hTime.congr_of_eventuallyEq heTime,hD,?_⟩
  intro i
  rw [hD,ContinuousLinearMap.comp_apply,oneParamWordColumnMap_single_dot,
    oneParamCanonicalNormalizedRightMatrix_single_dot]

end Actual

#check oneParamMovingPhysicalLeafTimes_norm_le_four_dot
#print axioms oneParamMovingPhysicalLeafTimes_norm_le_four_dot
#check oneParamActualReserveEndpoint_pairAt_four_dot
#print axioms oneParamActualReserveEndpoint_pairAt_four_dot
#check oneParamActualMovingCompactDomainDot
#print axioms oneParamActualMovingCompactDomainDot
#check oneParamActualMovingOpenDomainDot
#print axioms oneParamActualMovingOpenDomainDot
#check oneParamActualMovingDomain_collar_dot
#print axioms oneParamActualMovingDomain_collar_dot
#check oneParamActualMovingClockDot
#print axioms oneParamActualMovingClockDot
#check oneParamActualMovingClock_bounds_dot
#print axioms oneParamActualMovingClock_bounds_dot
#check oneParamNormalizedReserveVelocityDot
#print axioms oneParamNormalizedReserveVelocityDot
#check oneParamHeldFrame_actual_moving_geometry_dot
#print axioms oneParamHeldFrame_actual_moving_geometry_dot

end Wigner.Supplement51.Parametric
