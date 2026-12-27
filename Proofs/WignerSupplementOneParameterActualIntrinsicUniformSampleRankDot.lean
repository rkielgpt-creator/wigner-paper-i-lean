module

public import WignerSupplementOneParameterActualSelectedPureWordCoordinateDot
public import WignerPaperISteinStreetUniformSampledPolynomialRankForAllSmallStepsDot
public import WignerSupplementUniformActualTaylorRemainderDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Finset Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology ContDiff BigOperators Ring

/-- A fixed numerical rank chart case of actual normalized fields.
The following actual held-frame producer fills these data from
source29/30/31, not from an externally postulated Lie algebra.
The finite original word labels are preserved. -/
structure OneParamIntrinsicSampleRankDataDot {Q : Type*}
    (m n : ℕ) (w : Q→OneParamBracketWordDot) (J : ℕ→ℝ) (r : ℝ) where
  v : ℝ→Fin n→ℝ
  U : ℝ→(Fin n→ℝ)→L[ℝ](Fin n→ℝ)
  B : (Fin n→ℝ)→L[ℝ](Fin n→ℝ)→L[ℝ](Fin n→ℝ)
  v_smooth : ∀ t∈Ioo (-r) r,ContDiffAt ℝ ∞ v t
  U_smooth : ∀ t∈Ioo (-r) r,ContDiffAt ℝ ∞ U t
  v_jets : ∀ k t,t∈Ioo (-r) r→‖iteratedDeriv k v t‖≤J k
  U_jets : ∀ k t,t∈Ioo (-r) r→‖iteratedDeriv k U t‖≤
    oneParamODEJetEnvelopeDot (fun j=>(m:ℝ)^2*J 0*J j) k
  commutator : ∀ u v',B (B u v')=B u*B v'-B v'*B u
  radial_rec : FormalRadialAdjointDot (forgetContinuousBracketDot B)
    (ordinaryTaylorCoeffDot (fun t=>t • v t))
    (fun k=>(ordinaryTaylorCoeffDot U k).toLinearMap)
  selected : ∀ j : Fin n,∃ q : Q,
    pureWordEvalDot (forgetContinuousBracketDot B)
      (ordinaryTaylorCoeffDot (fun t=>t • v t))
      (ordinaryTaylorCoeffDot (fun t=>t • v t))
      (oneParamIntrinsicPureWordDot (w q))=(Pi.single j (1:ℝ) : Fin n→ℝ)

section ActualData
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ))
  (g : ℝ→ℝ→G) {p : ℝ}
  (A : OneParamWordBodyChartDot (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap) p
    (oneParamActualChartCoordinateBracketDot C e))
  (δ x : ℝ) (F : oneParamWordPointFrameDot A δ x) (J : ℕ→ℝ) (T r : ℝ)
  (P : OneParamActualLineHeldFrameDataDot C e g A δ x F J T r)

/-- Actual held-frame data produce the literal fixed-rank
sample inputs. In particular U is the real inverse group-adjoint
receiver, B the genuine intrinsic normalized bracket, and the
rank certificates are the original selected frame words. -/
def oneParamHeldFrame_intrinsicSampleRankDataDot
    (K : Set ℝ) (hg : PaperAnalyticGroupFamilyDot C K g) (hx : x∈K) :
    OneParamIntrinsicSampleRankDataDot m (oneParamWordPointRankDot A δ x)
      (fun k : A.table.indices=>k.1) J r := by
  let v := oneParamNormalizedBodyInFrameDot A δ x F
  let U := fun t : ℝ=>Ring.inverse (P.R t)
  let B := oneParamNormalizedFrameBilinearDot A δ x F
  have hAd := oneParamHeldFrame_actual_adjoint_all_jets_dot C e g A δ x F J T r P
  refine {
    v := v
    U := U
    B := B
    v_smooth := ?_
    U_smooth := ?_
    v_jets := ?_
    U_jets := ?_
    commutator := ?_
    radial_rec := oneParamHeldFrame_actual_radial_adjoint_coeff_dot C e g A δ x F J T r P
    selected := ?_ }
  · intro t ht
    exact (oneParamNormalizedBodyInFrame_analytic_dot A δ x F P.scale_mem
      (((abs_lt.mpr ht).le.trans P.radius_le_time).trans P.time_le_chart) P.parameter_near).contDiffAt
  · intro t ht
    exact (hAd.2.1 t ht).contDiffAt (isOpen_Ioo.mem_nhds ht)
  · intro k t ht
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
      P.body_jets k t ((abs_lt.mpr ht).le.trans P.radius_le_time)
  · intro k t ht
    exact (hAd.2.2 k t ht).2
  · intro u z
    exact oneParamHeldFrame_actual_bracket_commutator_dot C e g A δ x F J T r P u z
  · intro k
    exact ⟨F.pick k,oneParamHeldFrame_actual_selected_pure_word_coordinate_dot C e g A δ x F J T r P K hg hx k⟩

end ActualData

/-- A common finite ordinary coefficient cap from actual derivative
bounds on a collar containing zero. Only finite fixed orders up to
N enter; no analytic limit or parameter derivative is introduced. -/
theorem oneParamUniformFiniteOrdinaryCoeff_bound_dot {P V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : P→ℝ→V) (I : Set ℝ) (hzero : (0:ℝ)∈I)
    (hF : paperUniformDerivativeBoundDot f I) (N : ℕ) :
    ∃ R : ℝ,0≤R ∧ ∀ p (k : Fin (N+1)),‖ordinaryTaylorCoeffDot (f p) k.val‖≤R := by
  choose M hM hbound using hF
  let R := ∑ k : Fin (N+1),M k.val
  have hR : 0≤R := Finset.sum_nonneg (fun k _=>hM k.val)
  refine ⟨R,hR,?_⟩
  intro p k
  have hFac1 : (1:ℝ)≤(k.val.factorial:ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k.val)
  have hFac : 0<(k.val.factorial:ℝ) := zero_lt_one.trans_le hFac1
  have hInv' : (1:ℝ)/(k.val.factorial:ℝ)≤1 :=
    (div_le_iff₀ hFac).mpr (by simpa only [one_mul] using hFac1)
  have hInv : ((k.val.factorial:ℝ)⁻¹)≤1 := by simpa only [one_div] using hInv'
  unfold ordinaryTaylorCoeffDot
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hFac.le)]
  calc
    _ ≤ 1*‖iteratedDeriv k.val (f p) 0‖ := mul_le_mul_of_nonneg_right hInv (norm_nonneg _)
    _ = ‖iteratedDeriv k.val (f p) 0‖ := one_mul _
    _ ≤ M k.val := hbound k.val p 0 hzero
    _ ≤ R := Finset.single_le_sum (fun j _=>hM j.val) (Finset.mem_univ k)

/-- The same actual numerical rank case admits a positive Gram lower
bound for *every* sufficiently small common sampling mesh.
Both Bool-labelled sampling arrays are copies of the same actual
line and inverse adjoint; only first-axis original words enter the
certificates. The duplicate labels are copies of actual identical
one-line samples, not a second fictitious group curve. -/
theorem oneParamIntrinsicSampleRankData_forAllSmallSteps_dot
    {m n N : ℕ} {P Q : Type*} [Fintype Q] (w : Q→OneParamBracketWordDot)
    (J : ℕ→ℝ) (hJ : ∀ k,0≤J k) (r : ℝ) (hr : 0<r)
    (F : P→OneParamIntrinsicSampleRankDataDot m n w J r)
    (hdeg : ∀ q,oneParamBracketWordDegreeDot (w q)≤N) :
    ∃ h₀ : ℝ,0<h₀ ∧ h₀≤1 ∧ h₀*((N+1:ℕ):ℝ)≤r/2 ∧
      ∀ h : ℝ,0<h→h≤h₀→∃ c : ℝ,0<c ∧ ∀ p,
        c≤sampledOrbitGramDetDot (actualAxisSampleArrayDot (N:=N)
          (fun _ : Bool=> (F p).U) (fun _ : Bool=>fun t=>t • (F p).v t) h) := by
  let I := Ioo (-r) r
  let v := fun p : P=>(F p).v
  let U := fun p : P=>(F p).U
  let L := fun p : P=>fun t : ℝ=>t • v p t
  let K := fun k : ℕ=>(m:ℝ)^2*J 0*J k
  have hK (k : ℕ) : 0≤K k := mul_nonneg (mul_nonneg (sq_nonneg _) (hJ 0)) (hJ k)
  have hI0 : (0:ℝ)∈I := ⟨by linarith,hr⟩
  have hvs (p : P) (t : ℝ) (ht : t∈I) : ContDiffAt ℝ ∞ (v p) t := (F p).v_smooth t ht
  have hUs (p : P) (t : ℝ) (ht : t∈I) : ContDiffAt ℝ ∞ (U p) t := (F p).U_smooth t ht
  have hLs (p : P) (t : ℝ) (ht : t∈I) : ContDiffAt ℝ ∞ (L p) t :=
    contDiffAt_id.smul (hvs p t ht)
  have hvb : paperUniformDerivativeBoundDot v I :=
    fun k=>⟨J k,hJ k,fun p t ht=>(F p).v_jets k t ht⟩
  have hUb : paperUniformDerivativeBoundDot U I :=
    fun k=>⟨oneParamODEJetEnvelopeDot K k,oneParamODEJetEnvelope_nonneg_dot K hK k,
      fun p t ht=>(F p).U_jets k t ht⟩
  have hLb : paperUniformDerivativeBoundDot L I :=
    paperUniformDerivativeBound_radial_dot v I r (fun t ht=>(abs_lt.mpr ht).le) hvs hvb
  let R := r/2
  have hR : 0<R := div_pos hr zero_lt_two
  have hRI (t : ℝ) (ht : |t|≤R) : t∈I := abs_lt.mp (ht.trans_lt (by dsimp [R]; linarith))
  obtain ⟨RU,hRU,hCU⟩ := oneParamUniformFiniteOrdinaryCoeff_bound_dot U I hI0 hUb N
  obtain ⟨RL,hRL,hCL⟩ := oneParamUniformFiniteOrdinaryCoeff_bound_dot L I hI0 hLb N
  obtain ⟨MU,hMU,hBU⟩ := hUb 0
  obtain ⟨ML,hML,hBL⟩ := hLb 0
  obtain ⟨CU,hCU0,hRemU⟩ := paperUniformFiniteTaylorRemainder_dot U I R hR hRI hUs hUb N
  obtain ⟨CL,hCL0,hRemL⟩ := paperUniformFiniteTaylorRemainder_dot L I R hR hRI hLs hLb N
  let a := fun p : P=>fun _ : Bool=>U p
  let b := fun p : P=>fun _ : Bool=>L p
  let ac := fun p : P=>fun _ : Bool=>ordinaryTaylorCoeffDot (U p)
  let bc := fun p : P=>fun _ : Bool=>ordinaryTaylorCoeffDot (L p)
  let ε : ℝ := 1/(2*((n:ℝ)+1))
  have hε : 0<ε := by dsimp [ε]; positivity
  have hSmall : (n:ℝ)*ε<1 := by
    dsimp [ε]
    rw [←mul_div_assoc]
    exact (div_lt_iff₀ (by positivity : 0<2*((n:ℝ)+1))).mpr (by nlinarith)
  have hCoeff : ∀ p∈(Set.univ : Set P),
      ‖actualAxisCoefficientArrayDot (N:=N) (ac p) (bc p)‖≤max RU RL := by
    intro p _
    rw [Prod.norm_def,max_le_iff]
    constructor
    · exact (pi_norm_le_iff_of_nonneg (hRU.trans (le_max_left _ _))).mpr
        (fun k=>(hCU p k.2).trans (le_max_left _ _))
    · exact (pi_norm_le_iff_of_nonneg (hRL.trans (le_max_right _ _))).mpr
        (fun k=>(hCL p k.2).trans (le_max_right _ _))
  have hField : ∀ p∈(Set.univ : Set P),∀ i : Bool,∀ t : ℝ,|t|≤R→
      ‖a p i t‖≤max MU ML ∧ ‖b p i t‖≤max MU ML := by
    intro p _ i t ht
    have ha : ‖U p t‖≤MU := by simpa using hBU p t (hRI t ht)
    have hb : ‖L p t‖≤ML := by simpa using hBL p t (hRI t ht)
    exact ⟨ha.trans (le_max_left _ _),hb.trans (le_max_right _ _)⟩
  have hRemA : ∀ p∈(Set.univ : Set P),∀ i : Bool,∀ t : ℝ,|t|≤R→
      ‖a p i t-finiteTaylorPolynomialDot (fun k : Fin (N+1)=>ac p i k.val) t‖≤max CU CL*|t|^(N+1) := by
    intro p _ i t ht
    exact (hRemU p t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (abs_nonneg _) _))
  have hRemB : ∀ p∈(Set.univ : Set P),∀ i : Bool,∀ t : ℝ,|t|≤R→
      ‖b p i t-finiteTaylorPolynomialDot (fun k : Fin (N+1)=>bc p i k.val) t‖≤max CU CL*|t|^(N+1) := by
    intro p _ i t ht
    exact (hRemL p t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (abs_nonneg _) _))
  have hDeg (q : Q) : (pureWordDegreeDot (oneParamIntrinsicPureWordDot (w q))).1+
      (pureWordDegreeDot (oneParamIntrinsicPureWordDot (w q))).2≤N := by
    simpa only [oneParamIntrinsicPureWord_degree_dot,Prod.fst,Prod.snd,add_zero] using hdeg q
  obtain ⟨h₀,hh₀,hh₁,hhR,hGram⟩ :=
    actual_pure_axis_sampled_orbit_for_all_small_steps_dot (N:=N) (d:=n) (Set.univ : Set P)
      a b ac bc (fun p=>forgetContinuousBracketDot (F p).B) (fun p=>(F p).B)
      (fun p _ u z=>rfl) (fun p _ u z=>(F p).commutator u z)
      (fun p _ _=>(F p).radial_rec) (fun q=>oneParamIntrinsicPureWordDot (w q)) hDeg
      (fun p _ j=>(F p).selected j) hR (hCU0.trans (le_max_left _ _))
      (hMU.trans (le_max_left _ _)) hε hSmall hCoeff hField hRemA hRemB
  refine ⟨h₀,hh₀,hh₁,hhR,?_⟩
  intro h hh hh₀'
  obtain ⟨c,hc,hcGram⟩ := hGram h hh hh₀'
  exact ⟨c,hc,fun p=>hcGram p (Set.mem_univ _)⟩

/-- A finite collection of actual rank/chart cases has one common
sufficiently small positive mesh and one positive lower bound.
No compactness of the case's physical parameters is needed in
this elementary finite conjunction; each case's true uniformly
bounded fields supply its own small-mesh lemma. -/
theorem oneParamFiniteCases_common_positive_mesh_bound_dot {I : Type*} [Finite I]
    (H : ℝ) (hH : 0<H) (P : I→ℝ→ℝ→Prop)
    (hCase : ∀ i,∃ h₀ : ℝ,0<h₀ ∧ ∀ h,0<h→h≤h₀→∃ c : ℝ,0<c ∧ P i h c)
    (hMono : ∀ i h c c',c'≤c→P i h c→P i h c') :
    ∃ h c : ℝ,0<h ∧ h≤H ∧ 0<c ∧ ∀ i,P i h c := by
  classical
  let _ := Fintype.ofFinite I
  by_cases hI : Nonempty I
  · let _ : Nonempty I := hI
    choose h₀ hh₀ hP using hCase
    have hne : (Finset.univ : Finset I).Nonempty := Finset.univ_nonempty
    obtain ⟨i,_,hmin⟩ := (Finset.univ : Finset I).exists_min_image h₀ hne
    let h := min H (h₀ i)
    have hh : 0<h := lt_min hH (hh₀ i)
    have hLe (j : I) : h≤h₀ j := (min_le_right _ _).trans (hmin j (Finset.mem_univ j))
    choose c hc hC using (fun j=>hP j h hh (hLe j))
    obtain ⟨j,_,hcmin⟩ := (Finset.univ : Finset I).exists_min_image c hne
    exact ⟨h,c j,hh,min_le_left _ _,hc j,fun k=>hMono k h (c k) (c j)
      (hcmin k (Finset.mem_univ k)) (hC k)⟩
  · exact ⟨H,1,hH,le_rfl,one_pos,fun i=>False.elim (hI ⟨i⟩)⟩

section RankCases
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ))
  (g : ℝ→ℝ→G) {p : ℝ}
  (A : OneParamWordBodyChartDot (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap) p
    (oneParamActualChartCoordinateBracketDot C e))
  (K : Set ℝ) (J : ℕ→ℝ) (T r : ℝ) (n : ℕ)

/-- A literal fixed numerical rank subset of the actual held-frame
family. The rank equality below merely identifies its finite
coordinate type, not a derivative or continuity assumption. -/
structure OneParamIntrinsicHeldRankCaseDot where
  x : ℝ
  x_mem : x∈K
  δ : ℝ
  F : oneParamWordPointFrameDot A δ x
  data : OneParamActualLineHeldFrameDataDot C e g A δ x F J T r
  rank_eq : oneParamWordPointRankDot A δ x=n

/-- Transport only the numerical coordinate dimension of the
actual held rank data. The real analytic fields and the genuine
chosen frame are unchanged; at the actual rank the cast is rfl. -/
def oneParamIntrinsicHeldRankCaseDataDot
    (hg : PaperAnalyticGroupFamilyDot C K g)
    (s : OneParamIntrinsicHeldRankCaseDot C e g A K J T r n) :
    OneParamIntrinsicSampleRankDataDot m n (fun k : A.table.indices=>k.1) J r :=
  cast (congrArg (fun k=>OneParamIntrinsicSampleRankDataDot m k
    (fun i : A.table.indices=>i.1) J r) s.rank_eq)
    (oneParamHeldFrame_intrinsicSampleRankDataDot C e g A s.δ s.x s.F J T r s.data K hg s.x_mem)

/-- Common sufficiently small mesh for any one literal fixed rank
case of any actual selected original chart. The degree order N may
be enlarged to the common maximum of all selected chart degrees. -/
theorem oneParamActualHeldRankCase_forAllSmallSteps_dot
    (hg : PaperAnalyticGroupFamilyDot C K g) (hJ : ∀ k,0≤J k) (hr : 0<r)
    (N : ℕ) (hdeg : ∀ k : A.table.indices,oneParamBracketWordDegreeDot k.1≤N) :
    ∃ h₀ : ℝ,0<h₀ ∧ h₀≤1 ∧ h₀*((N+1:ℕ):ℝ)≤r/2 ∧
      ∀ h : ℝ,0<h→h≤h₀→∃ c : ℝ,0<c ∧
        ∀ s : OneParamIntrinsicHeldRankCaseDot C e g A K J T r n,
          let F := oneParamIntrinsicHeldRankCaseDataDot C e g A K J T r n hg s
          c≤sampledOrbitGramDetDot (actualAxisSampleArrayDot (N:=N)
            (fun _ : Bool=>F.U) (fun _ : Bool=>fun t=>t • F.v t) h) :=
  oneParamIntrinsicSampleRankData_forAllSmallSteps_dot
    (fun k : A.table.indices=>k.1) J hJ r hr
      (oneParamIntrinsicHeldRankCaseDataDot C e g A K J T r n hg) hdeg

end RankCases

section Compact
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) (g : ℝ→ℝ→G)

/-- Actual compact real-parameter intrinsic one-line family sampled
rank. One chart cover, derivative cap sequence, time collar, common
coefficient degree N, positive common mesh h, and common Gram lower
bound c are chosen before the variable parameter and scale.
For each actual held frame the rectangular Gram is the true sampled
inverse adjoint and radial left-body orbit Gram in that frame's own
generated dimension. The finite chart×rank cases are used only to
unify numerical constants; no moving frame or inverse condition
number is used. Both sample labels refer to the same actual line.
This is the analytic rank input, not the abstract group scalar
almost-orthogonality or TV conclusion. -/
theorem oneParamActualLine_intrinsicUniformSampledRank_dot
    (K : Set ℝ) (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g) :
    let e := oneParamActualChartCoordinateEquivDot E
    ∃ (A : OneParamWordBodyChartCompactCoverDot
        (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap)
        (oneParamActualChartCoordinateBracketDot C e) K)
      (J : ℕ→ℝ) (T r : ℝ) (N : ℕ) (h c : ℝ),
      0<T ∧ T≤A.radius ∧ 0<r ∧ r≤T ∧ (∀ k,0≤J k) ∧
      0<h ∧ h≤1 ∧ h*((N+1:ℕ):ℝ)≤r/2 ∧ 0<c ∧
      ∀ u∈K,∃ p∈A.selected,∀ δ∈Icc (0:ℝ) 1,
        ∃ (F : oneParamWordPointFrameDot (A.chart p) δ u)
          (P : OneParamActualLineHeldFrameDataDot C e g (A.chart p) δ u F J T r),
          c≤sampledOrbitGramDetDot (actualAxisSampleArrayDot (N:=N)
            (fun _ : Bool=>fun t=>Ring.inverse (P.R t))
            (fun _ : Bool=>fun t=>t • oneParamNormalizedBodyInFrameDot (A.chart p) δ u F t) h) := by
  classical
  let e := oneParamActualChartCoordinateEquivDot E
  let m := Module.finrank ℝ E
  obtain ⟨A,J,T,r,hT,hTA,hr,hrT,hJ,hFrame⟩ := oneParamActualLine_compact_held_frame_word_data_dot C g K hK hg
  let N := A.selected.sup (fun p=>(A.chart p).table.indices.sup oneParamBracketWordDegreeDot)
  let I := {p : K // p∈A.selected}×Fin (m+1)
  let H := min 1 ((r/2)/((N+1:ℕ):ℝ))
  have hH : 0<H := lt_min one_pos (div_pos (div_pos hr zero_lt_two) (by positivity))
  let Good (i : I) (h c : ℝ) : Prop :=
    ∀ s : OneParamIntrinsicHeldRankCaseDot C e g (A.chart i.1.1) K J T r i.2.val,
      let F := oneParamIntrinsicHeldRankCaseDataDot C e g (A.chart i.1.1) K J T r i.2.val hg s
      c≤sampledOrbitGramDetDot (actualAxisSampleArrayDot (N:=N)
        (fun _ : Bool=>F.U) (fun _ : Bool=>fun t=>t • F.v t) h)
  have hCase (i : I) : ∃ h₀ : ℝ,0<h₀ ∧ ∀ h,0<h→h≤h₀→∃ c : ℝ,0<c ∧ Good i h c := by
    have hdeg (k : (A.chart i.1.1).table.indices) : oneParamBracketWordDegreeDot k.1≤N :=
      (Finset.le_sup (f:=oneParamBracketWordDegreeDot) k.property).trans
        (Finset.le_sup (f:=fun p=>(A.chart p).table.indices.sup oneParamBracketWordDegreeDot) i.1.property)
    obtain ⟨h₀,hh₀,_,_,hc⟩ := oneParamActualHeldRankCase_forAllSmallSteps_dot C e g
      (A.chart i.1.1) K J T r i.2.val hg hJ hr N hdeg
    exact ⟨h₀,hh₀,hc⟩
  have hMono (i : I) (h c c' : ℝ) (hle : c'≤c) (hc : Good i h c) : Good i h c' :=
    fun s=>hle.trans (hc s)
  obtain ⟨h,c,hh,hhH,hc,hGood⟩ := oneParamFiniteCases_common_positive_mesh_bound_dot H hH Good hCase hMono
  have hh₁ : h≤1 := hhH.trans (min_le_left _ _)
  have hhR : h*((N+1:ℕ):ℝ)≤r/2 :=
    (le_div_iff₀ (by positivity : 0<((N+1:ℕ):ℝ))).mp (hhH.trans (min_le_right _ _))
  refine ⟨A,J,T,r,N,h,c,hT,hTA,hr,hrT,hJ,hh,hh₁,hhR,hc,?_⟩
  intro u hu
  obtain ⟨p,hp,hF⟩ := hFrame u hu
  refine ⟨p,hp,?_⟩
  intro δ hδ
  obtain ⟨F,⟨P⟩⟩ := hF δ hδ
  let d := oneParamWordPointRankDot (A.chart p) δ u
  have hd : d≤m := oneParamFiniteSpanRank_le_fin_dot (oneParamWordBodyChartScaledColumnDot (A.chart p) δ u)
  let i : I := (⟨p,hp⟩,⟨d,Nat.lt_succ_of_le hd⟩)
  let s : OneParamIntrinsicHeldRankCaseDot C e g (A.chart p) K J T r d :=
    ⟨u,hu,δ,F,P,rfl⟩
  refine ⟨F,P,?_⟩
  have hOut := hGood i s
  change c≤sampledOrbitGramDetDot (actualAxisSampleArrayDot (N:=N)
    (fun _ : Bool=>fun t=>Ring.inverse (P.R t))
    (fun _ : Bool=>fun t=>t • oneParamNormalizedBodyInFrameDot (A.chart p) δ u F t) h)
  exact hOut

end Compact

#print axioms oneParamHeldFrame_intrinsicSampleRankDataDot
#print axioms oneParamUniformFiniteOrdinaryCoeff_bound_dot
#print axioms oneParamIntrinsicSampleRankData_forAllSmallSteps_dot
#print axioms oneParamFiniteCases_common_positive_mesh_bound_dot
#print axioms oneParamIntrinsicHeldRankCaseDataDot
#print axioms oneParamActualHeldRankCase_forAllSmallSteps_dot
#print axioms oneParamActualLine_intrinsicUniformSampledRank_dot

end Wigner.Supplement51.Parametric
