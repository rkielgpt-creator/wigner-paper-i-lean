module

public import WignerSupplementOneParameterActualIntrinsicFixedMeshDegreeReserveCountDot
public import WignerSupplementOneParameterActualIntrinsicPositiveReserveSampleFactorDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Finset Matrix Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology ContDiff BigOperators Ring Matrix

/-- For every actual numerical generated rank up to a fixed
ambient bound, a common bounded exact matrix factorization
transfers the positive sampled Gram lower bound to the complete
fixed canonical row matrix. The scalar constants are first
chosen for each finite numerical dimension and then minimized.
No moving frame, parameter compactness or limiting group is
assumed. Rank zero has its genuine empty square determinant. -/
theorem oneParamIntrinsicBoundedFactorGram_rankUniform_dot (m N n : ℕ)
    {B c : ℝ} (hB : 0≤B) (hc : 0<c) :
    ∃ c' : ℝ,0<c' ∧ ∀ d≤m,
      ∀ (M : Matrix (Fin d) (Fin (n*4)) ℝ)
        (D : Matrix (Fin (n*4)) (PureAxisColumnDot d N) ℝ),
      (∀ i j,|M i j|≤B)→(∀ j k,|D j k|≤1)→
      c≤((M*D)*(M*D)ᴴ).det→c'≤(M*Mᴴ).det := by
  classical
  have hCase (d : Fin (m+1)) : ∃ c' : ℝ,0<c' ∧
      ∀ (M : Matrix (Fin d.val) (Fin (n*4)) ℝ)
        (D : Matrix (Fin (n*4)) (PureAxisColumnDot d.val N) ℝ),
      (∀ i j,|M i j|≤B)→(∀ j k,|D j k|≤1)→
      c≤((M*D)*(M*D)ᴴ).det→c'≤(M*Mᴴ).det := by
    let P := {p : Matrix (Fin d.val) (Fin (n*4)) ℝ ×
        Matrix (Fin (n*4)) (PureAxisColumnDot d.val N) ℝ //
        (∀ i j,|p.1 i j|≤B) ∧ (∀ j k,|p.2 j k|≤1) ∧ c≤((p.1*p.2)*(p.1*p.2)ᴴ).det}
    obtain ⟨c',hc',h⟩ := bounded_matrix_factor_gram_uniform_dot
      (fun p : P=>p.1.1) (fun p : P=>p.1.2) hB zero_le_one hc
      (fun p=>p.2.1) (fun p=>p.2.2.1) (fun p=>p.2.2.2)
    refine ⟨c',hc',?_⟩
    intro M D hM hD hRank
    exact h (⟨(M,D),hM,hD,hRank⟩ : P)
  choose c' hc' hC using hCase
  obtain ⟨i,_,hMin⟩ := (Finset.univ : Finset (Fin (m+1))).exists_min_image c' Finset.univ_nonempty
  refine ⟨c' i,hc' i,?_⟩
  intro d hd M D hM hD hRank
  let j : Fin (m+1) := ⟨d,Nat.lt_succ_of_le hd⟩
  exact (hMin j (Finset.mem_univ j)).trans (hC j M D hM hD hRank)

/-- The same real scalar entry cap at derivative order zero
as in the actual canonical right-matrix all-order jet theorem.
It depends only on the actual ambient m, common held body
jet sequence J and the fixed full word length. -/
def oneParamIntrinsicCanonicalMatrixCapDot (m M : ℕ) (J : ℕ→ℝ) (k : ℕ) : ℝ :=
  let K := oneParamODEJetEnvelopeDot (fun n : ℕ=>(m:ℝ)^2*J 0*J n)
  let B := fun n=>max (J n) (oneParamWordJetProductMajorDot K J n)
  ∑ l∈Finset.range (M+1),oneParamWordJetProductMajorDot
    (oneParamCoordinateWordJetMajorDot K l) (oneParamWordJetProductMajorDot K B) k

theorem oneParamIntrinsicCanonicalMatrixCap_nonneg_dot (m M : ℕ)
    (J : ℕ→ℝ) (hJ : ∀ k,0≤J k) (k : ℕ) :
    0≤oneParamIntrinsicCanonicalMatrixCapDot m M J k := by
  let K := oneParamODEJetEnvelopeDot (fun n : ℕ=>(m:ℝ)^2*J 0*J n)
  let B := fun n=>max (J n) (oneParamWordJetProductMajorDot K J n)
  have hK : ∀ n,0≤K n := oneParamODEJetEnvelope_nonneg_dot _
    (fun n=>mul_nonneg (mul_nonneg (sq_nonneg _) (hJ 0)) (hJ n))
  have hB (n : ℕ) : 0≤B n := (hJ n).trans (le_max_left _ _)
  apply Finset.sum_nonneg
  intro l _
  exact oneParamWordJetProductMajor_nonneg_dot _ _
    (oneParamCoordinateWordJetMajor_nonneg_dot K hK l)
    (oneParamWordJetProductMajor_nonneg_dot K B hK hB) k

section Actual
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ))
  (g : ℝ→ℝ→G)

/-- True compact analytic collar of both actual positive
inner-word sign patterns, for the fixed physical word length,
before the real τ or any sample mesh is selected. The motion
endpoint has its own true collar; the caller may take the
minimum of these two actual positive collars. -/
theorem oneParamIntrinsicPositiveReserve_word_collar_dot (n : ℕ)
    (K : Set ℝ) (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g) :
    ∃ R : ℝ,0<R ∧ ∀ u∈K,∀ y : Fin (n*4)→ℝ,‖y‖≤R→∀ flip : Bool,
      OneParamActualEndpointPairAtDot C
        (oneParamActualLineCoordinateWordDot g (oneParamCanonicalWordIndicesDot
          (oneParamIntrinsicReserveSignsDot n flip)))
        (oneParamActualLineCoordinateWordDot g []) (u,y) :=
  oneParamActualLine_finite_word_pair_compact_collar_dot C g K hK hg
    (fun flip : Bool=>oneParamCanonicalWordIndicesDot (oneParamIntrinsicReserveSignsDot n flip))
    (fun _=>[])

/-- A canonical right-column entry is controlled by the order-zero term of the
actual coordinate column estimate. The prefix length selects one summand in
the common bound, and the physical rate is at most one. -/
theorem oneParamIntrinsicCanonicalColumnEntry_le_dot {p : ℝ}
    (A : OneParamWordBodyChartDot (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap) p
      (oneParamActualChartCoordinateBracketDot C e))
    (δ u : ℝ) (F : oneParamWordPointFrameDot A δ u) (J : ℕ→ℝ) (T r : ℝ)
    (P : OneParamActualLineHeldFrameDataDot C e g A δ u F J T r)
    (hJ : ∀ k,0≤J k) {M : ℕ} (b : Fin M→Bool) (rates x : Fin M→ℝ)
    (hRates : ∀ j,rates j∈Icc (0:ℝ) 1)
    (hTime : oneParamCanonicalScaleMapDot rates x∈oneParamCoordinateWordBoxDot M r)
    (i : Fin (oneParamWordPointRankDot A δ u)) (j : Fin M) :
    |oneParamCanonicalNormalizedRightColumnDot P.R (fun t=>Ring.inverse (P.R t))
      (oneParamNormalizedBodyInFrameDot A δ u F) b rates x j i|≤
        oneParamIntrinsicCanonicalMatrixCapDot m M J 0 := by
  let pre := oneParamCanonicalWordPrefixDot b j
  let K := oneParamODEJetEnvelopeDot (fun n : ℕ=>(m:ℝ)^2*J 0*J n)
  let B := fun n=>max (J n) (oneParamWordJetProductMajorDot K J n)
  let f := fun l=>oneParamWordJetProductMajorDot (oneParamCoordinateWordJetMajorDot K l)
    (oneParamWordJetProductMajorDot K B) 0
  have hK : ∀ n,0≤K n := oneParamODEJetEnvelope_nonneg_dot _
    (fun n=>mul_nonneg (mul_nonneg (sq_nonneg _) (hJ 0)) (hJ n))
  have hB (n : ℕ) : 0≤B n := (hJ n).trans (le_max_left _ _)
  have hf (l : ℕ) : 0≤f l :=
    oneParamWordJetProductMajor_nonneg_dot _ _
      (oneParamCoordinateWordJetMajor_nonneg_dot K hK l)
      (oneParamWordJetProductMajor_nonneg_dot K B hK hB) 0
  have hlen : pre.length∈Finset.range (M+1) := by
    rw [Finset.mem_range]
    exact lt_of_le_of_lt (List.length_take_le _ _) (Nat.lt_succ_of_lt j.isLt)
  have hbound : f pre.length≤∑ l∈Finset.range (M+1),f l :=
    Finset.single_le_sum (fun l _=>hf l) hlen
  have hCol := ((oneParamHeldFrame_actual_coordinate_word_column_jets_dot
    C e g A δ u F J T r P pre [] (b j) j).2.2.1 0 _ hTime).2
  rw [norm_iteratedFDeriv_zero] at hCol
  rw [← Real.norm_eq_abs]
  refine (norm_le_pi_norm _ i).trans ?_
  rw [oneParamCanonicalNormalizedRightColumnDot,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (hRates j).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hRates j).2).trans (hCol.trans hbound)

/-- Actual full canonical physical reserve Gram lower bound for
the intrinsic one-real-parameter analytic family. The same
already fixed chart cover A, derivative sequence J, time collar
r and held frame data are used throughout.

N is its literal finite original word degree maximum. The
positive block count n is fixed across generated ranks before
the true compact word and motion chart collars and τ. The
positive h is then chosen below this very τ by the actual
same-family rank proof. A common positive full Gram lower bound
is chosen before all variable parameters, scales, frames,
fine/coarse ratios and flips. The sample point depends only
on the fixed numerical generated rank, the fixed h, and flip;
not on the parameter, frame, scale or fine/coarse ratio.

The full entry cap is the actual right-column jet cap from
the genuine same-frame data, not an assumed matrix estimate.
All physical canonical axes are fixed for this word length. -/
theorem oneParamActualHeldFamily_intrinsicCanonicalPositiveGram_dot
    (K : Set ℝ) (hg : PaperAnalyticGroupFamilyDot C K g)
    (A : OneParamWordBodyChartCompactCoverDot
      (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap)
      (oneParamActualChartCoordinateBracketDot C e) K)
    (J : ℕ→ℝ) (T r τ R : ℝ) (hr : 0<r) (hτ : 0<τ) (hτ1 : τ≤1)
    (hτr : 4*τ<r) (hτR : 4*τ≤R) (hJ : ∀ k,0≤J k)
    (hFrame : ∀ u∈K,∃ p∈A.selected,∀ δ∈Icc (0:ℝ) 1,
      ∃ F : oneParamWordPointFrameDot (A.chart p) δ u,
        Nonempty (OneParamActualLineHeldFrameDataDot C e g (A.chart p) δ u F J T r)) :
    let N := A.selected.sup (fun p=>(A.chart p).table.indices.sup oneParamBracketWordDegreeDot)
    let n := oneParamIntrinsicCommonReserveCountDot m N
    (∀ u∈K,∀ y : Fin (n*4)→ℝ,‖y‖≤R→∀ flip : Bool,
      OneParamActualEndpointPairAtDot C
        (oneParamActualLineCoordinateWordDot g (oneParamCanonicalWordIndicesDot
          (oneParamIntrinsicReserveSignsDot n flip)))
        (oneParamActualLineCoordinateWordDot g []) (u,y)) →
    ∃ h c : ℝ,0<h ∧ h≤1 ∧ h*((N+1:ℕ):ℝ)≤r/2 ∧ h*((N+1:ℕ):ℝ)≤τ ∧ 0<c ∧
      ∀ u∈K,∃ p∈A.selected,∀ δ∈Icc (0:ℝ) 1,
        ∃ (F : oneParamWordPointFrameDot (A.chart p) δ u)
          (P : OneParamActualLineHeldFrameDataDot C e g (A.chart p) δ u F J T r),
          ∀ ρ∈Icc (0:ℝ) 1,∀ flip : Bool,
          let d := oneParamWordPointRankDot (A.chart p) δ u
          let L := sampledCommonLiteralLettersDot (d:=d) (N:=N) h
          let x := oneParamIntrinsicReserveProfileDot n τ flip L 0
          let b := oneParamIntrinsicReserveSignsDot n flip
          let rates := oneParamIntrinsicReserveRatesDot n τ ρ
          let W := oneParamCanonicalPhysicalWordDot (fun t=>g u (δ*t)) b rates
          let M : Matrix (Fin d) (Fin (n*4)) ℝ := fun i j=>
            oneParamCanonicalNormalizedRightColumnDot P.R (fun t=>Ring.inverse (P.R t))
              (oneParamNormalizedBodyInFrameDot (A.chart p) δ u F) b rates x j i
          W x=1 ∧ ‖x‖≤1 ∧ c≤(M*Mᴴ).det ∧
            (∀ i j,|M i j|≤oneParamIntrinsicCanonicalMatrixCapDot m (n*4) J 0) := by
  classical
  dsimp only
  intro hCollar
  let N := A.selected.sup (fun p=>(A.chart p).table.indices.sup oneParamBracketWordDegreeDot)
  let n := oneParamIntrinsicCommonReserveCountDot m N
  let B := oneParamIntrinsicCanonicalMatrixCapDot m (n*4) J 0
  obtain ⟨h,c₀,hh,hh₁,hhR,hhτ,hc₀,hRank⟩ :=
    oneParamActualHeldFamily_intrinsicFixedMeshDegree_cap_dot C e g K hg A J T r τ hr hτ hJ hFrame
  obtain ⟨c,hc,hAll⟩ := oneParamIntrinsicBoundedFactorGram_rankUniform_dot m N n
    (oneParamIntrinsicCanonicalMatrixCap_nonneg_dot m (n*4) J hJ 0) hc₀
  refine ⟨h,c,hh,hh₁,hhR,hhτ,hc,?_⟩
  intro u hu
  obtain ⟨p,hp,hP⟩ := hRank u hu
  refine ⟨p,hp,?_⟩
  intro δ hδ
  obtain ⟨F,P,hGram⟩ := hP δ hδ
  refine ⟨F,P,?_⟩
  intro ρ hρ flip
  let d := oneParamWordPointRankDot (A.chart p) δ u
  let L := sampledCommonLiteralLettersDot (d:=d) (N:=N) h
  let x := oneParamIntrinsicReserveProfileDot n τ flip L 0
  let dirs := oneParamIntrinsicReserveProfileDirectionDot n τ flip L
  let b := oneParamIntrinsicReserveSignsDot n flip
  let rates := oneParamIntrinsicReserveRatesDot n τ ρ
  let W := oneParamCanonicalPhysicalWordDot (fun t=>g u (δ*t)) b rates
  let M : Matrix (Fin d) (Fin (n*4)) ℝ := fun i j=>
    oneParamCanonicalNormalizedRightColumnDot P.R (fun t=>Ring.inverse (P.R t))
      (oneParamNormalizedBodyInFrameDot (A.chart p) δ u F) b rates x j i
  let D : Matrix (Fin (n*4)) (PureAxisColumnDot d N) ℝ := fun i k=>dirs k i
  let a := actualAxisSampleArrayDot (N:=N) (fun _ : Bool=>fun t=>Ring.inverse (P.R t))
    (fun _ : Bool=>fun t=>t • oneParamNormalizedBodyInFrameDot (A.chart p) δ u F t) h
  have hd : d≤m := oneParamFiniteSpanRank_le_fin_dot
    (oneParamWordBodyChartScaledColumnDot (A.chart p) δ u)
  have hLen : L.length≤n := oneParamIntrinsicCommonReserveCount_large_dot hd h
  have hCollar' : ∀ u∈K,∀ y : Fin (n*4)→ℝ,‖y‖≤R→
      OneParamActualEndpointPairAtDot C
        (oneParamActualLineCoordinateWordDot g (oneParamCanonicalWordIndicesDot b))
        (oneParamActualLineCoordinateWordDot g []) (u,y) :=
    fun q hq y hy=>hCollar q hq y hy flip
  obtain ⟨hOne,hx,hDir,hTime,_,hFactor⟩ :=
    oneParamHeldFrame_actual_positive_reserve_sample_factor_dot C e g (A.chart p) δ u F J T r P
      (N:=N) (n:=n) K hu (hg.identity u hu) hδ h τ ρ R hh hτ (by linarith)
      (by linarith) hρ hhR hhτ flip hLen hCollar'
  have hRates : ∀ i,rates i∈Icc (0:ℝ) 1 := by
    intro i
    exact ⟨(oneParamIntrinsicReserveRates_nonneg_le_dot n hτ hρ i).1,
      (oneParamIntrinsicReserveRates_nonneg_le_dot n hτ hρ i).2.trans hτ1⟩
  have hEntry : ∀ i j,|M i j|≤B :=
    oneParamIntrinsicCanonicalColumnEntry_le_dot C e g (A.chart p) δ u F J T r P hJ b rates x hRates hTime
  have hD : ∀ i k,|D i k|≤1 := by
    intro i k
    change |dirs k i|≤1
    rw [←Real.norm_eq_abs]
    exact (norm_le_pi_norm (dirs k) i).trans (hDir k)
  have hFactor' : M*D=sampledOrbitMatrixDot a := hFactor
  have hRank' : c₀≤((M*D)*(M*D)ᴴ).det := by
    rw [hFactor']
    exact hGram
  exact ⟨hOne,hx,hAll d hd M D hEntry hD hRank',hEntry⟩

end Actual

#print axioms oneParamIntrinsicCanonicalColumnEntry_le_dot
#print axioms oneParamIntrinsicBoundedFactorGram_rankUniform_dot
#print axioms oneParamIntrinsicCanonicalMatrixCap_nonneg_dot
#print axioms oneParamIntrinsicPositiveReserve_word_collar_dot
#print axioms oneParamActualHeldFamily_intrinsicCanonicalPositiveGram_dot

end Wigner.Supplement51.Parametric
