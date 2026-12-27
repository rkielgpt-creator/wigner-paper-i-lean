module
public import WignerSupplementOneParameterActualCanonicalCompactCoefficientGramDot
public import WignerSupplementOneParameterActualMovingGeometryDot
public import WignerSupplementOneParameterActualIntrinsicCanonicalPositiveGramDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Metric Matrix Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology Matrix BigOperators

/-- Actual dimension-independent ratios in the literal
four-slot positive blocks. Coarse slots use one and fine slots
use the physical fine/coarse ratio. -/
def oneParamIntrinsicReserveRatioDot (n : ℕ) (ρ : ℝ) : Fin (n*4)→ℝ :=
  oneParamIntrinsicReserveRatesDot n 1 ρ

theorem oneParamIntrinsicReserveRatio_mem_dot (n : ℕ) {ρ : ℝ} (hρ : ρ∈Icc (0:ℝ) 1)
    (i : Fin (n*4)) : oneParamIntrinsicReserveRatioDot n ρ i∈Icc (0:ℝ) 1 :=
  oneParamIntrinsicReserveRates_nonneg_le_dot n zero_lt_one hρ i

theorem oneParamIntrinsicReserveRates_ratio_dot (n : ℕ) (τ ρ : ℝ) (i : Fin (n*4)) :
    oneParamIntrinsicReserveRatesDot n τ ρ i=τ*oneParamIntrinsicReserveRatioDot n ρ i := by
  unfold oneParamIntrinsicReserveRatioDot oneParamIntrinsicReserveRatesDot oneParamIntrinsicReserveBlockRateDot
  split <;> simp_all

/-- The one literal sample point at a fixed numerical generated
rank and one actual sign flip. It is independent of the physical
parameter, held frame, scale and fine/coarse ratio. -/
def oneParamIntrinsicCanonicalSamplePointDot (d N n : ℕ) (h τ : ℝ) (flip : Bool) :
    Fin (n*4)→ℝ :=
  oneParamIntrinsicReserveProfileDot n τ flip (sampledCommonLiteralLettersDot (d:=d) (N:=N) h) 0

/-- The exact compact coefficient family for a fixed numerical
rank and actual sign flip, using the literal sample point. -/
def oneParamIntrinsicCanonicalCompactParamDot (d N n : ℕ) (h τ C K c : ℝ) (flip : Bool) :
    Set (PaperWordCoefficientArrayDot (Fin (n*4)) (Fin d→ℝ)) :=
  oneParamCanonicalCoefficientPositiveSetDot τ C K c
    (oneParamIntrinsicCanonicalSamplePointDot d N n h τ flip)

section Actual
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ))
  (g : ℝ→ℝ→G)

/-- One coherent noncircular choice for the actual held family.
The original selected word degrees and entire positive reserve
length are fixed first. Choose both genuine physical chart
collars and the common true signed-atom analytic interval;
then choose one physical clock τ, sufficiently small also for
the radius-three outside reserve slots. Only then choose the
literal common sampled mesh and positive full actual Gram.

All actual coefficient arrays belong to the corresponding
fixed-rank/flip compact analytic family, with exact full physical
canonical matrix equality on the radius-four open cube. In
particular both the true sample rank and genuine analytic
compactness hold on the SAME actual family, with the SAME τ,
h, sign pattern, physical word and held frames. -/
theorem oneParamActualHeldFamily_compactGram_choice_dot
    (K : Set ℝ) (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g)
    (A : OneParamWordBodyChartCompactCoverDot
      (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap)
      (oneParamActualChartCoordinateBracketDot C e) K)
    (J : ℕ→ℝ) (T r : ℝ) (hr : 0<r) (hJ : ∀ k,0≤J k)
    (hFrame : ∀ u∈K,∃ p∈A.selected,∀ δ∈Icc (0:ℝ) 1,
      ∃ F : oneParamWordPointFrameDot (A.chart p) δ u,
        Nonempty (OneParamActualLineHeldFrameDataDot C e g (A.chart p) δ u F J T r)) :
    let N := A.selected.sup (fun p=>(A.chart p).table.indices.sup oneParamBracketWordDegreeDot)
    let n := oneParamIntrinsicCommonReserveCountDot m N
    ∃ τ R C₀ K₀ h c : ℝ,0<τ ∧ 3*τ≤1 ∧ 4*(3*τ)<r ∧ 4*(3*τ)≤R ∧
      0≤C₀ ∧ 1≤K₀ ∧ 4*τ<1/(2*K₀) ∧
      0<h ∧ h≤1 ∧ h*((N+1:ℕ):ℝ)≤r/2 ∧ h*((N+1:ℕ):ℝ)≤τ ∧ 0<c ∧
      (∀ u∈K,∀ y : OneParamReservePhysicalLeafTimesDot 3 (n*4),‖y‖≤R→
        ∀ (b : Bool) (bB : Fin 3→Bool) (bW : Fin (n*4)→Bool),
        OneParamActualEndpointPairAtDot C (oneParamReserveMotionWordExprDot g b bB)
          (oneParamReserveInnerWordExprDot g bW) (u,y)) ∧
      (∀ d≤m,∀ flip : Bool,
        let P := oneParamIntrinsicCanonicalCompactParamDot d N n h τ C₀ K₀ c flip
        let U := ball (0:Fin (n*4)→ℝ) 4
        IsCompact P ∧
          (∀ i j,PaperJointDirectionalAnalyticDot
            (fun θ x=>oneParamCanonicalCoefficientWordMatrixDot τ θ x i j) P U) ∧
          PaperJointDirectionalAnalyticDot (oneParamCanonicalCoefficientGramDot τ) P U ∧
          ∀ θ∈P,∃ x∈U,oneParamCanonicalCoefficientGramDot τ θ x≠0) ∧
      ∀ u∈K,∃ p∈A.selected,∀ δ∈Icc (0:ℝ) 1,
        ∃ (F : oneParamWordPointFrameDot (A.chart p) δ u)
          (D : OneParamActualLineHeldFrameDataDot C e g (A.chart p) δ u F J T r),
        ∀ ρ∈Icc (0:ℝ) 1,∀ flip : Bool,
        let d := oneParamWordPointRankDot (A.chart p) δ u
        let x₀ := oneParamIntrinsicCanonicalSamplePointDot d N n h τ flip
        let b := oneParamIntrinsicReserveSignsDot n flip
        let a := oneParamIntrinsicReserveRatioDot n ρ
        let rates := oneParamIntrinsicReserveRatesDot n τ ρ
        let U := fun t=>Ring.inverse (D.R t)
        let v := oneParamNormalizedBodyInFrameDot (A.chart p) δ u F
        let θ := oneParamCanonicalAtomCoefficientArrayDot D.R U v b a
        let M := oneParamCanonicalNormalizedRightMatrixDot D.R U v b rates
        let W := oneParamCanonicalPhysicalWordDot (fun t=>g u (δ*t)) b rates
        W x₀=1 ∧ ‖x₀‖≤1 ∧ c≤(M x₀*(M x₀)ᴴ).det ∧
        θ∈oneParamIntrinsicCanonicalCompactParamDot d N n h τ C₀ K₀ c flip ∧
        ∀ x∈ball (0:Fin (n*4)→ℝ) 4,oneParamCanonicalCoefficientWordMatrixDot τ θ x=M x := by
  classical
  let N := A.selected.sup (fun p=>(A.chart p).table.indices.sup oneParamBracketWordDegreeDot)
  let n := oneParamIntrinsicCommonReserveCountDot m N
  obtain ⟨s,C₀,K₀,hs,hsr,hC₀,hK₀,hsK,hAtoms⟩ :=
    oneParamActualHeldFamily_signedAtoms_series_dot C e g K hK hg A J T r hr hJ
  obtain ⟨R₁,hR₁,hCollar₁⟩ :=
    oneParamReserveWordPair_compact_collar_dot C g 3 (n*4) K hK hg
  obtain ⟨R₂,hR₂,hCollar₂⟩ :=
    oneParamIntrinsicPositiveReserve_word_collar_dot C g n K hK hg
  let R := min R₁ R₂
  have hR : 0<R := lt_min hR₁ hR₂
  let σ := oneParamActualMovingClockDot r R
  obtain ⟨hσ,hσ1,hσr,hσR⟩ := oneParamActualMovingClock_bounds_dot hr hR
  let τ := min (σ/3) (s/8)
  have hτ : 0<τ := lt_min (div_pos hσ (by norm_num)) (div_pos hs (by norm_num))
  have hτ3 : 3*τ≤σ := by
    have h := min_le_left (σ/3) (s/8)
    dsimp only [τ]
    linarith
  have hτ1 : 3*τ≤1 := hτ3.trans hσ1
  have hτr : 4*(3*τ)<r := (mul_le_mul_of_nonneg_left hτ3 (by norm_num)).trans_lt hσr
  have hτR : 4*(3*τ)≤R := (mul_le_mul_of_nonneg_left hτ3 (by norm_num)).trans hσR
  have hτ4r : 4*τ<r := by linarith
  have hτ4R : 4*τ≤R := by linarith
  have hτs : 4*τ<s := by
    have h := min_le_right (σ/3) (s/8)
    dsimp only [τ]
    linarith
  have hRange := hτs.trans_le hsK
  have hCollar : ∀ u∈K,∀ y : OneParamReservePhysicalLeafTimesDot 3 (n*4),‖y‖≤R→
      ∀ (b : Bool) (bB : Fin 3→Bool) (bW : Fin (n*4)→Bool),
      OneParamActualEndpointPairAtDot C (oneParamReserveMotionWordExprDot g b bB)
        (oneParamReserveInnerWordExprDot g bW) (u,y) :=
    fun u hu y hy=>hCollar₁ u hu y (hy.trans (min_le_left _ _))
  have hRankCollar : ∀ u∈K,∀ y : Fin (n*4)→ℝ,‖y‖≤R→∀ flip : Bool,
      OneParamActualEndpointPairAtDot C
        (oneParamActualLineCoordinateWordDot g (oneParamCanonicalWordIndicesDot
          (oneParamIntrinsicReserveSignsDot n flip)))
        (oneParamActualLineCoordinateWordDot g []) (u,y) :=
    fun u hu y hy=>hCollar₂ u hu y (hy.trans (min_le_right _ _))
  obtain ⟨h,c,hh,hh1,hhR,hhτ,hc,hGram⟩ :=
    oneParamActualHeldFamily_intrinsicCanonicalPositiveGram_dot C e g K hg A J T r τ R hr hτ
      (by linarith) hτ4r hτ4R hJ hFrame hRankCollar
  have hxSample (d : ℕ) (flip : Bool) :
      oneParamIntrinsicCanonicalSamplePointDot d N n h τ flip∈ball (0:Fin (n*4)→ℝ) 4 := by
    have h := (oneParamIntrinsicReserveSample_bounds_dot (d:=d) (N:=N) (n:=n)
      h τ 0 r hh hτ (by linarith) (by norm_num) hhτ flip).1
    apply Metric.mem_ball.mpr
    rw [dist_zero_right]
    exact h.trans_lt (by norm_num)
  have hCompact (d : ℕ) (flip : Bool) :=
    oneParamCanonicalCoefficientPositiveSet_grammar_dot d (n*4) τ C₀ K₀ c hτ.le hC₀ hK₀ hc hRange
      (oneParamIntrinsicCanonicalSamplePointDot d N n h τ flip) (hxSample d flip)
  refine ⟨τ,R,C₀,K₀,h,c,hτ,hτ1,hτr,hτR,hC₀,hK₀,hRange,hh,hh1,hhR,hhτ,hc,hCollar,?_,?_⟩
  · intro d _ flip
    have hD := hCompact d flip
    exact ⟨hD.1,hD.2.2.2.1,hD.2.2.2.2.1,hD.2.2.2.2.2.2⟩
  · intro u hu
    obtain ⟨p,hp,hP⟩ := hGram u hu
    refine ⟨p,hp,?_⟩
    intro δ hδ
    obtain ⟨F,D,hRank⟩ := hP δ hδ
    refine ⟨F,D,?_⟩
    intro ρ hρ flip
    let d := oneParamWordPointRankDot (A.chart p) δ u
    let x₀ := oneParamIntrinsicCanonicalSamplePointDot d N n h τ flip
    let b := oneParamIntrinsicReserveSignsDot n flip
    let a := oneParamIntrinsicReserveRatioDot n ρ
    let rates := oneParamIntrinsicReserveRatesDot n τ ρ
    let U := fun t=>Ring.inverse (D.R t)
    let v := oneParamNormalizedBodyInFrameDot (A.chart p) δ u F
    let θ := oneParamCanonicalAtomCoefficientArrayDot D.R U v b a
    let M := oneParamCanonicalNormalizedRightMatrixDot D.R U v b rates
    let W := oneParamCanonicalPhysicalWordDot (fun t=>g u (δ*t)) b rates
    have hRank' := hRank ρ hρ flip
    have ha (i : Fin (n*4)) : a i∈Icc (0:ℝ) 1 := oneParamIntrinsicReserveRatio_mem_dot n hρ i
    obtain ⟨hBox,hMatrix⟩ :=
      oneParamHeldFrame_actualCoefficientArray_box_matrix_dot C e g (A.chart p) δ u F J T r D
        s C₀ K₀ τ hτ hτs hsr (hAtoms u hu p hp δ hδ F D)
        b rates a ha (oneParamIntrinsicReserveRates_ratio_dot n τ ρ)
    have hEq := oneParamCanonicalCoefficientGram_matrix_eq_dot τ θ x₀ (M x₀)
      (hMatrix x₀ (hxSample d flip))
    have hPos : c≤oneParamCanonicalCoefficientGramDot τ θ x₀ := by
      rw [hEq]
      exact hRank'.2.2.1
    have hMem : θ∈oneParamIntrinsicCanonicalCompactParamDot d N n h τ C₀ K₀ c flip :=
      (hCompact d flip).2.2.1 θ hBox hPos
    exact ⟨hRank'.1,hRank'.2.1,hRank'.2.2.1,hMem,hMatrix⟩

end Actual

#check oneParamIntrinsicReserveRatioDot
#print axioms oneParamIntrinsicReserveRatioDot
#check oneParamIntrinsicReserveRatio_mem_dot
#print axioms oneParamIntrinsicReserveRatio_mem_dot
#check oneParamIntrinsicReserveRates_ratio_dot
#print axioms oneParamIntrinsicReserveRates_ratio_dot
#check oneParamIntrinsicCanonicalSamplePointDot
#print axioms oneParamIntrinsicCanonicalSamplePointDot
#check oneParamIntrinsicCanonicalCompactParamDot
#print axioms oneParamIntrinsicCanonicalCompactParamDot
#check oneParamActualHeldFamily_compactGram_choice_dot
#print axioms oneParamActualHeldFamily_compactGram_choice_dot

end Wigner.Supplement51.Parametric
