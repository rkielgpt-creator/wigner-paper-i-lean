module

public import WignerSupplementOneParameterActualIndexedIntrinsicUniformSampleRankDot
public import WignerSupplementOneParameterActualIntrinsicCanonicalPositiveGramDot
public import WignerSupplementOneParameterActualCanonicalScaledMatrixJetsDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Finset Matrix Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology ContDiff BigOperators Ring Matrix

variable {G E X I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [LocallyCompactSpace G] [T2Space G] [Fintype I]
  (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ))
  (g : X→ℝ→G) (K : Set X)
  (P : OneParamIndexedFrozenHeldFamilyDot (I:=I) C e g K)

omit [FiniteDimensional ℝ X] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G] in
/-- The actual original compact parameter set supplies a common
chart collar for the two literal signed positive reserve words,
with the word shape fixed by the deterministic global original
degree before the analytic clock and the sampling mesh. -/
theorem oneParamIndexedActualPositiveReserve_word_collar_dot
    (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g) :
    let n := oneParamIntrinsicCommonReserveCountDot m P.meshDegree
    ∃ R : ℝ,0<R ∧ ∀ u∈K,∀ y : Fin (n*4)→ℝ,‖y‖≤R→∀ flip : Bool,
      OneParamActualEndpointPairAtDot C
        (oneParamActualLineCoordinateWordDot g (oneParamCanonicalWordIndicesDot
          (oneParamIntrinsicReserveSignsDot n flip)))
        (oneParamActualLineCoordinateWordDot g []) (u,y) := by
  dsimp only
  exact oneParamActualLine_finite_word_pair_compact_collar_dot C g K hK hg
    (fun flip : Bool=>oneParamCanonicalWordIndicesDot
      (oneParamIntrinsicReserveSignsDot (oneParamIntrinsicCommonReserveCountDot m P.meshDegree) flip))
    (fun _=>[])

omit [FiniteDimensional ℝ X] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G] in
/-- Freeze the physical original parameter in any literal signed
word pair, including the later reserve-motion and inner-word shapes.
The actual analytic pair statement pulls back along an affine
dummy-parameter map; the source/inverse/product/insertion data are
identical, and the original vector of physical times is unchanged. -/
theorem oneParamIndexedFrozen_word_pair_pullback_dot
    {N : ℕ} (pre suf : List (Bool×Fin N)) (u : X)
    (p : ℝ) (y : Fin N→ℝ)
    (h : OneParamActualEndpointPairAtDot C
      (oneParamActualLineCoordinateWordDot g pre)
      (oneParamActualLineCoordinateWordDot g suf) (u,y)) :
    OneParamActualEndpointPairAtDot C
      (oneParamActualLineCoordinateWordDot (oneParamFreezeActualFamilyDot g u) pre)
      (oneParamActualLineCoordinateWordDot (oneParamFreezeActualFamilyDot g u) suf) (p,y) := by
  let f : (ℝ×(Fin N→ℝ))→(X×(Fin N→ℝ)) := fun z=>(u,z.2)
  have hF : AnalyticAt ℝ f (p,y) :=
    analyticAt_const.prod ((ContinuousLinearMap.snd ℝ ℝ (Fin N→ℝ)).analyticAt (p,y))
  exact oneParamActualEndpointPairAt_comp_dot C (f:=f) (y:=(p,y)) h hF

omit [FiniteDimensional ℝ X] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G] in
/-- Pull the genuine original compact X chart word/inverse/product
collar back along the constant original-parameter analytic affine
slice. This is the VERY SAME common physical collar, not a new
existential chart radius for each u. The dummy parameter is only
used to invoke the prior actual held-frame factor theorem. -/
theorem oneParamIndexedActualPositiveReserve_frozen_collar_dot
    {n : ℕ} (R : ℝ)
    (hCollar : ∀ u∈K,∀ y : Fin (n*4)→ℝ,‖y‖≤R→∀ flip : Bool,
      OneParamActualEndpointPairAtDot C
        (oneParamActualLineCoordinateWordDot g (oneParamCanonicalWordIndicesDot
          (oneParamIntrinsicReserveSignsDot n flip)))
        (oneParamActualLineCoordinateWordDot g []) (u,y))
    (u : K) (flip : Bool) (p : ℝ) (y : Fin (n*4)→ℝ) (hy : ‖y‖≤R) :
    OneParamActualEndpointPairAtDot C
      (oneParamActualLineCoordinateWordDot (oneParamFreezeActualFamilyDot g u.val)
        (oneParamCanonicalWordIndicesDot (oneParamIntrinsicReserveSignsDot n flip)))
      (oneParamActualLineCoordinateWordDot (oneParamFreezeActualFamilyDot g u.val) []) (p,y) := by
  exact oneParamIndexedFrozen_word_pair_pullback_dot C g
    (oneParamCanonicalWordIndicesDot (oneParamIntrinsicReserveSignsDot n flip)) []
    u.val p y (hCollar u.val u.property y hy flip)

omit [FiniteDimensional ℝ X] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G] in
/-- The full actual canonical physical Gram lower bound in arbitrary
finite-dimensional original compact parameter families, from the
same indexed actual held-frame data. The original X collar is
chosen before τ, which is chosen before the sampled mesh h. Positive
reserve words and rates are literal, and the fixed canonical column
matrix is the true same-held normalized right-logarithmic matrix.

Every valid actual frame F and its data D satisfy the same h,c.
Thus the subsequent actual compact coefficient/TV family can keep
exactly its own held data; neither a second frame choice nor an
input rank nor an input entry cap is required. -/
theorem oneParamIndexedActualHeldFamily_intrinsicCanonicalPositiveGram_dot
    (hg : PaperAnalyticGroupFamilyDot C K g)
    (τ R : ℝ) (hτ : 0<τ) (hτ1 : τ≤1)
    (hτr : 4*τ<P.r) (hτR : 4*τ≤R) :
    let N := P.meshDegree
    let n := oneParamIntrinsicCommonReserveCountDot m N
    (∀ u∈K,∀ y : Fin (n*4)→ℝ,‖y‖≤R→∀ flip : Bool,
      OneParamActualEndpointPairAtDot C
        (oneParamActualLineCoordinateWordDot g (oneParamCanonicalWordIndicesDot
          (oneParamIntrinsicReserveSignsDot n flip)))
        (oneParamActualLineCoordinateWordDot g []) (u,y)) →
    ∃ h c : ℝ,0<h ∧ h≤1 ∧ h*((N+1:ℕ):ℝ)≤P.r/2 ∧ h*((N+1:ℕ):ℝ)≤τ ∧ 0<c ∧
      ∀ (u : K) (δ : ℝ),δ∈Icc (0:ℝ) 1→
      ∀ (F : oneParamWordPointFrameDot (P.chart u) δ 0)
        (D : OneParamActualLineHeldFrameDataDot C e (oneParamFreezeActualFamilyDot g u.val)
          (P.chart u) δ 0 F P.J P.T P.r),
        ∀ ρ∈Icc (0:ℝ) 1,∀ flip : Bool,
        let d := oneParamWordPointRankDot (P.chart u) δ 0
        let L := sampledCommonLiteralLettersDot (d:=d) (N:=N) h
        let x := oneParamIntrinsicReserveProfileDot n τ flip L 0
        let b := oneParamIntrinsicReserveSignsDot n flip
        let rates := oneParamIntrinsicReserveRatesDot n τ ρ
        let W := oneParamCanonicalPhysicalWordDot (fun t=>g u.val (δ*t)) b rates
        let M := oneParamCanonicalNormalizedRightMatrixDot D.R (fun t=>Ring.inverse (D.R t))
          (oneParamNormalizedBodyInFrameDot (P.chart u) δ 0 F) b rates x
        W x=1 ∧ ‖x‖≤1 ∧ c≤(M*Mᴴ).det ∧
          (∀ i j,|M i j|≤oneParamIntrinsicCanonicalMatrixCapDot m (n*4) P.J 0) := by
  classical
  dsimp only
  intro hCollar
  let N := P.meshDegree
  let n := oneParamIntrinsicCommonReserveCountDot m N
  let B := oneParamIntrinsicCanonicalMatrixCapDot m (n*4) P.J 0
  obtain ⟨h,c₀,hh,hh₁,hhR,hhτ,hc₀,hRank⟩ :=
    oneParamIndexedActualHeldFamily_intrinsicFixedMeshDegree_cap_dot C e g K P hg τ hτ
  obtain ⟨c,hc,hAll⟩ := oneParamIntrinsicBoundedFactorGram_rankUniform_dot m N n
    (oneParamIntrinsicCanonicalMatrixCap_nonneg_dot m (n*4) P.J P.jet_nonnegative 0) hc₀
  refine ⟨h,c,hh,hh₁,hhR,hhτ,hc,?_⟩
  intro u δ hδ F D ρ hρ flip
  let gf := oneParamFreezeActualFamilyDot g u.val
  let A := P.chart u
  let d := oneParamWordPointRankDot A δ 0
  let L := sampledCommonLiteralLettersDot (d:=d) (N:=N) h
  let x := oneParamIntrinsicReserveProfileDot n τ flip L 0
  let dirs := oneParamIntrinsicReserveProfileDirectionDot n τ flip L
  let b := oneParamIntrinsicReserveSignsDot n flip
  let rates := oneParamIntrinsicReserveRatesDot n τ ρ
  let W := oneParamCanonicalPhysicalWordDot (fun t=>g u.val (δ*t)) b rates
  let M := oneParamCanonicalNormalizedRightMatrixDot D.R (fun t=>Ring.inverse (D.R t))
    (oneParamNormalizedBodyInFrameDot A δ 0 F) b rates x
  let Q : Matrix (Fin (n*4)) (PureAxisColumnDot d N) ℝ := fun i k=>dirs k i
  let a := actualAxisSampleArrayDot (N:=N) (fun _ : Bool=>fun t=>Ring.inverse (D.R t))
    (fun _ : Bool=>fun t=>t • oneParamNormalizedBodyInFrameDot A δ 0 F t) h
  have hGram : c₀≤sampledOrbitGramDetDot a := hRank u δ F D
  have hd : d≤m := oneParamFiniteSpanRank_le_fin_dot (oneParamWordBodyChartScaledColumnDot A δ 0)
  have hLen : L.length≤n := oneParamIntrinsicCommonReserveCount_large_dot hd h
  have hCollar' : ∀ p∈(Set.univ : Set ℝ),∀ y : Fin (n*4)→ℝ,‖y‖≤R→
      OneParamActualEndpointPairAtDot C
        (oneParamActualLineCoordinateWordDot gf (oneParamCanonicalWordIndicesDot b))
        (oneParamActualLineCoordinateWordDot gf []) (p,y) :=
    fun p _ y hy=>oneParamIndexedActualPositiveReserve_frozen_collar_dot C g K R hCollar u flip p y hy
  obtain ⟨hOne,hx,hDir,hTime,_,hFactor⟩ :=
    oneParamHeldFrame_actual_positive_reserve_sample_factor_dot C e gf A δ 0 F P.J P.T P.r D
      (N:=N) (n:=n) (Set.univ : Set ℝ) (Set.mem_univ _) (hg.identity u.val u.property)
      hδ h τ ρ R hh hτ (by linarith) (by linarith) hρ hhR hhτ flip hLen hCollar'
  have hRates : ∀ i,rates i∈Icc (0:ℝ) 1 := by
    intro i
    exact ⟨(oneParamIntrinsicReserveRates_nonneg_le_dot n hτ hρ i).1,
      (oneParamIntrinsicReserveRates_nonneg_le_dot n hτ hρ i).2.trans hτ1⟩
  obtain ⟨_,_,hJet⟩ := oneParamHeldFrame_actual_canonical_rightMatrix_jets_dot
    C e gf A δ 0 F P.J P.T P.r D b rates hRates
  have hEntry : ∀ i j,|M i j|≤B := by
    intro i j
    have h := hJet 0 x hTime i j
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using! h
  have hQ : ∀ i k,|Q i k|≤1 := by
    intro i k
    change |dirs k i|≤1
    rw [←Real.norm_eq_abs]
    exact (norm_le_pi_norm (dirs k) i).trans (hDir k)
  have hFactor' : M*Q=sampledOrbitMatrixDot a := hFactor
  have hRank' : c₀≤((M*Q)*(M*Q)ᴴ).det := by
    rw [hFactor']
    exact hGram
  exact ⟨hOne,hx,hAll d hd M Q hEntry hQ hRank',hEntry⟩

#check oneParamIndexedActualPositiveReserve_word_collar_dot
#print axioms oneParamIndexedActualPositiveReserve_word_collar_dot
#check oneParamIndexedFrozen_word_pair_pullback_dot
#print axioms oneParamIndexedFrozen_word_pair_pullback_dot
#check oneParamIndexedActualPositiveReserve_frozen_collar_dot
#print axioms oneParamIndexedActualPositiveReserve_frozen_collar_dot
#check oneParamIndexedActualHeldFamily_intrinsicCanonicalPositiveGram_dot
#print axioms oneParamIndexedActualHeldFamily_intrinsicCanonicalPositiveGram_dot
end Wigner.Supplement51.Parametric
