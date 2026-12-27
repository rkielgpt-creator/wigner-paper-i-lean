module
public import WignerSupplementOneParameterActualHeldFamilyGeometricFieldsDot
public import WignerSupplementActualSignedRightFieldGeometricDot
public import WignerSupplementActualSignedWordContractedGeometricDot
public import WignerSupplementActualUniformAnalyticSeriesDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Finset Metric Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology ContDiff BigOperators

/-- Signed normalized adjoint of a contracted actual letter.
A positive letter has forward R; an inverse letter has U. -/
def oneParamContractedAdjointAtomDot {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R U : ℝ→F→L[ℝ]F) (b : Bool) (a t : ℝ) : F→L[ℝ]F :=
  if b then R (a*t) else U (a*t)

/-- The signed right logarithmic atom body, contracted by the
literal real scale ratio. The positive right body is R v;
the inverse right body is -v by the actual inverse identities.
The fixed outer sampling clock τ is applied separately to
the independent normalized coordinate x. -/
def oneParamContractedRightBodyAtomDot {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : ℝ→F→L[ℝ]F) (v : ℝ→F) (b : Bool) (a t : ℝ) : F :=
  a • (if b then R (a*t) (v (a*t)) else -(v (a*t)))

structure OneParamThreeFieldGeomDatumDot (d : ℕ) (C K : ℝ) where
  v : ℝ→Fin d→ℝ
  R : ℝ→(Fin d→ℝ)→L[ℝ](Fin d→ℝ)
  U : ℝ→(Fin d→ℝ)→L[ℝ](Fin d→ℝ)
  analytic_v : AnalyticAt ℝ v 0
  analytic_R : AnalyticAt ℝ R 0
  analytic_U : AnalyticAt ℝ U 0
  bound_v : ∀ n,‖ordinaryTaylorCoeffDot v n‖≤C*K^n
  bound_R : ∀ n,‖ordinaryTaylorCoeffDot R n‖≤C*K^n
  bound_U : ∀ n,‖ordinaryTaylorCoeffDot U n‖≤C*K^n

/-- Under the one common actual geometric field bound, the
true signed contracted atom fields have one geometric bound
across all numerical ranks and all real ratios in [0,1].
The actual varying CLM application uses the existing true
Taylor convolution theorem over the entire fixed-rank subtype.
No derivative of the varying frame or ratio is used. -/
theorem oneParamSignedContractedAtoms_all_ranks_geometric_dot
    (m : ℕ) {C K : ℝ} (hC : 0≤C) (hK : 1≤K) :
    ∃ D L : ℝ,0≤D ∧ 1≤L ∧ ∀ d≤m,∀ P : OneParamThreeFieldGeomDatumDot d C K,
      ∀ b : Bool,∀ a∈Icc (0:ℝ) 1,∀ n : ℕ,
        ‖ordinaryTaylorCoeffDot (oneParamContractedAdjointAtomDot P.R P.U b a) n‖≤D*L^n ∧
        ‖ordinaryTaylorCoeffDot (oneParamContractedRightBodyAtomDot P.R P.v b a) n‖≤D*L^n := by
  classical
  have hEach (d : Fin (m+1)) : ∃ D L : ℝ,0≤D ∧ 1≤L ∧
      ∀ P : OneParamThreeFieldGeomDatumDot d.val C K,∀ b : Bool,∀ a∈Icc (0:ℝ) 1,∀ n : ℕ,
        ‖ordinaryTaylorCoeffDot (oneParamContractedAdjointAtomDot P.R P.U b a) n‖≤D*L^n ∧
        ‖ordinaryTaylorCoeffDot (oneParamContractedRightBodyAtomDot P.R P.v b a) n‖≤D*L^n := by
    let P := OneParamThreeFieldGeomDatumDot d.val C K
    let F := Fin d.val→ℝ
    let : IsBoundedSMul (F→L[ℝ]F) F :=
      IsBoundedSMul.of_norm_smul_le (fun A v=>A.le_opNorm v)
    let : IsScalarTower ℝ (F→L[ℝ]F) F := ⟨fun _ _ _=>rfl⟩
    have hRG : paperUniformTaylorGeomBoundDot (fun z : P=>z.R) :=
      ⟨C,K,hC,hK,fun z=>z.bound_R⟩
    have hVG : paperUniformTaylorGeomBoundDot (fun z : P=>z.v) :=
      ⟨C,K,hC,hK,fun z=>z.bound_v⟩
    obtain ⟨C₁,K₁,hC₁,hK₁,hRV⟩ := paperUniformTaylorGeomBound_clmApply_dot
      (fun z : P=>z.R) (fun z : P=>z.v) (fun z=>z.analytic_R.contDiffAt)
      (fun z=>z.analytic_v.contDiffAt) hRG hVG
    let D := max C C₁
    let L := max K K₁
    have hD : 0≤D := hC.trans (le_max_left _ _)
    refine ⟨D,L,hD,hK.trans (le_max_left _ _),?_⟩
    intro z b a ha n
    let A := fun t : ℝ=>if b then z.R t else z.U t
    let w := fun t : ℝ=>if b then z.R t (z.v t) else -(z.v t)
    have hA : AnalyticAt ℝ A 0 := by
      cases b with
      | true => exact z.analytic_R
      | false => exact z.analytic_U
    have hw : AnalyticAt ℝ w 0 := by
      cases b with
      | true => exact z.analytic_R.smul z.analytic_v
      | false => exact z.analytic_v.neg
    have h₀ (k : ℕ) : C*K^k≤D*L^k :=
      mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (zero_le_one.trans hK) (le_max_left _ _) _)
        (by positivity) hD
    have h₁ (k : ℕ) : C₁*K₁^k≤D*L^k :=
      mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (zero_le_one.trans hK₁) (le_max_right _ _) _)
        (by positivity) hD
    have hAB : ‖ordinaryTaylorCoeffDot A n‖≤D*L^n := by
      cases b with
      | true => exact (z.bound_R n).trans (h₀ n)
      | false => exact (z.bound_U n).trans (h₀ n)
    have hWB : ‖ordinaryTaylorCoeffDot w n‖≤D*L^n := by
      cases b with
      | true => exact (hRV z n).trans (h₁ n)
      | false =>
        change ‖ordinaryTaylorCoeffDot (fun t : ℝ=>-(z.v t)) n‖≤D*L^n
        rw [ordinaryTaylorCoeff_neg_dot,norm_neg]
        exact (z.bound_v n).trans (h₀ n)
    have hPow (k : ℕ) : |a|^k≤1 := by
      rw [abs_of_nonneg ha.1]
      simpa only [one_pow] using pow_le_pow_left₀ ha.1 ha.2 k
    constructor
    · change ‖ordinaryTaylorCoeffDot (fun t=>A (a*t)) n‖≤D*L^n
      rw [ordinaryTaylorCoeff_actual_scale_dot A hA a n,norm_smul,Real.norm_eq_abs,abs_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hPow n)).trans hAB
    · change ‖ordinaryTaylorCoeffDot (fun t=>a • w (a*t)) n‖≤D*L^n
      rw [ordinaryTaylorCoeff_smul_actual_scale_dot w hw a n,norm_smul,Real.norm_eq_abs,abs_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hPow (n+1))).trans hWB
  choose D L hD hL h using hEach
  let D₀ := ∑ d : Fin (m+1),D d
  let L₀ := 1+∑ d : Fin (m+1),L d
  have hD₀ : 0≤D₀ := Finset.sum_nonneg (fun d _=>hD d)
  have hLsum : 0≤∑ d : Fin (m+1),L d :=
    Finset.sum_nonneg (fun d _=>zero_le_one.trans (hL d))
  have hL₀ : 1≤L₀ := by dsimp only [L₀]; linarith
  refine ⟨D₀,L₀,hD₀,hL₀,?_⟩
  intro d hd P b a ha n
  let j : Fin (m+1) := ⟨d,Nat.lt_succ_of_le hd⟩
  have hdj : D j≤D₀ := Finset.single_le_sum (fun k _=>hD k) (Finset.mem_univ j)
  have hlj : L j≤L₀ := by
    have hj := Finset.single_le_sum (fun k _=>zero_le_one.trans (hL k)) (Finset.mem_univ j)
    dsimp only [L₀]
    linarith
  have hab := mul_le_mul hdj (pow_le_pow_left₀ (zero_le_one.trans (hL j)) hlj n)
    (pow_nonneg (zero_le_one.trans (hL j)) n) hD₀
  exact ⟨(h j P b a ha n).1.trans hab,(h j P b a ha n).2.trans hab⟩

/-- Pointwise analytic signed atom fields on the actual smaller
time interval, using genuine fixed-ratio contraction. -/
theorem oneParamContractedAtoms_analytic_dot {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R U : ℝ→F→L[ℝ]F) (v : ℝ→F) (b : Bool) (a t : ℝ)
    (hv : AnalyticAt ℝ v (a*t)) (hR : AnalyticAt ℝ R (a*t)) (hU : AnalyticAt ℝ U (a*t)) :
    AnalyticAt ℝ (oneParamContractedAdjointAtomDot R U b a) t ∧
      AnalyticAt ℝ (oneParamContractedRightBodyAtomDot R v b a) t := by
  let : IsBoundedSMul (F→L[ℝ]F) F :=
    IsBoundedSMul.of_norm_smul_le (fun A v=>A.le_opNorm v)
  let : IsScalarTower ℝ (F→L[ℝ]F) F := ⟨fun _ _ _=>rfl⟩
  have hMap : AnalyticAt ℝ (fun z : ℝ=>a*z) t := analyticAt_const.mul analyticAt_id
  cases b with
  | true =>
    exact ⟨hR.comp hMap,analyticAt_const.smul ((hR.comp hMap).smul (hv.comp hMap))⟩
  | false =>
    exact ⟨hU.comp hMap,analyticAt_const.smul ((hv.comp hMap).neg)⟩

/-- Actual coefficient series recovers the physical function
on a *prescribed* common smaller analytic interval, rather than a
new interval depending on that function. This is the existing
one-dimensional genuine analytic identity argument with its
radius retained explicitly. -/
theorem oneParamActualGeomSeries_on_fixed_interval_dot {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ→E) (s C K : ℝ) (hs : 0<s) (hC : 0≤C) (hK : 1≤K) (hsK : s≤K⁻¹)
    (hf : ∀ t∈Ioo (-s) s,AnalyticAt ℝ f t)
    (hB : ∀ n,‖ordinaryTaylorCoeffDot f n‖≤C*K^n) :
    ∀ t∈Ioo (-s) s,(paperScalarCoefficientFormalSeriesDot (ordinaryTaylorCoeffDot f)).sum t=f t := by
  let a := ordinaryTaylorCoeffDot f
  let g := (paperScalarCoefficientFormalSeriesDot a).sum
  let I := Ioo (-s) s
  have h₀ : (0:ℝ)∈I := ⟨by linarith,hs⟩
  have hG : AnalyticOnNhd ℝ g I := by
    intro t ht
    exact paperScalarCoefficientFormalSeries_analyticAt_dot a C K hC hK hB t
      ((abs_lt.mpr ht).trans_le hsK)
  have hEq := (show AnalyticOnNhd ℝ f I from hf).eqOn_of_preconnected_of_eventuallyEq
    hG ((convex_Ioo _ _).isPreconnected) h₀
    (paperActualTaylorCoefficientFormalSeries_germ_dot f (hf 0 h₀))
  intro t ht
  exact (hEq ht).symm

section Actual
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ))
  (g : ℝ→ℝ→G)

/-- One true common analytic radius and geometric coefficient
box for every literal signed contracted atom of the actual
held family, with both atom series agreeing with the actual
fields on that very interval. This is chosen before the
outer word clocks and the sampled mesh, and works even when
the actual generated rank drops. -/
theorem oneParamActualHeldFamily_signedAtoms_series_dot
    (K : Set ℝ) (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g)
    (A : OneParamWordBodyChartCompactCoverDot
      (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap)
      (oneParamActualChartCoordinateBracketDot C e) K)
    (J : ℕ→ℝ) (T r : ℝ) (hr : 0<r) (hJ : ∀ n,0≤J n) :
    ∃ s C₀ K₀ : ℝ,0<s ∧ s≤r ∧ 0≤C₀ ∧ 1≤K₀ ∧ s≤1/(2*K₀) ∧
      ∀ u∈K,∀ p∈A.selected,∀ δ∈Icc (0:ℝ) 1,
        ∀ (F : oneParamWordPointFrameDot (A.chart p) δ u)
          (D : OneParamActualLineHeldFrameDataDot C e g (A.chart p) δ u F J T r),
        ∀ b : Bool,∀ a∈Icc (0:ℝ) 1,
        let U := fun t=>Ring.inverse (D.R t)
        let v := oneParamNormalizedBodyInFrameDot (A.chart p) δ u F
        let A₀ := oneParamContractedAdjointAtomDot D.R U b a
        let w₀ := oneParamContractedRightBodyAtomDot D.R v b a
        (∀ n,‖ordinaryTaylorCoeffDot A₀ n‖≤C₀*K₀^n ∧
          ‖ordinaryTaylorCoeffDot w₀ n‖≤C₀*K₀^n) ∧
        ∀ t∈Ioo (-s) s,
          (paperScalarCoefficientFormalSeriesDot (ordinaryTaylorCoeffDot A₀)).sum t=A₀ t ∧
          (paperScalarCoefficientFormalSeriesDot (ordinaryTaylorCoeffDot w₀)).sum t=w₀ t := by
  obtain ⟨S,C₁,K₁,hS,hSr,hC₁,hK₁,hFields⟩ :=
    oneParamActualHeldFamily_allFields_geometric_dot C e g K hK hg A J T r hr hJ
  obtain ⟨C₀,K₀,hC₀,hK₀,hAtoms⟩ :=
    oneParamSignedContractedAtoms_all_ranks_geometric_dot m hC₁ hK₁
  let s := min S (1/(2*K₀))
  have hs : 0<s := lt_min hS (by positivity)
  have hsS : s≤S := min_le_left _ _
  have hsHalf : s≤1/(2*K₀) := min_le_right _ _
  have hKpos : 0<K₀ := zero_lt_one.trans_le hK₀
  have hHalf : 1/(2*K₀)≤K₀⁻¹ := by
    apply (div_le_iff₀ (by positivity : 0<2*K₀)).mpr
    calc
      (1:ℝ)≤2 := by norm_num
      _ = K₀⁻¹*(2*K₀) := by rw [show K₀⁻¹*(2*K₀)=2*(K₀⁻¹*K₀) by ring,
        inv_mul_cancel₀ hKpos.ne',mul_one]
  have hsK := hsHalf.trans hHalf
  refine ⟨s,C₀,K₀,hs,hsS.trans hSr,hC₀,hK₀,hsHalf,?_⟩
  intro u hu p hp δ hδ F D b a ha
  let U := fun t=>Ring.inverse (D.R t)
  let v := oneParamNormalizedBodyInFrameDot (A.chart p) δ u F
  let d := oneParamWordPointRankDot (A.chart p) δ u
  let A₀ := oneParamContractedAdjointAtomDot D.R U b a
  let w₀ := oneParamContractedRightBodyAtomDot D.R v b a
  obtain ⟨hAnal,hGeo⟩ := hFields u hu p hp δ hδ F D
  have h0 : (0:ℝ)∈Ioo (-S) S := ⟨by linarith,hS⟩
  have hh := hAnal 0 h0
  let P : OneParamThreeFieldGeomDatumDot d C₁ K₁ :=
    ⟨v,D.R,U,hh.1,hh.2.1,hh.2.2,fun n=>(hGeo n).1,fun n=>(hGeo n).2.1,fun n=>(hGeo n).2.2⟩
  have hd : d≤m := oneParamFiniteSpanRank_le_fin_dot
    (oneParamWordBodyChartScaledColumnDot (A.chart p) δ u)
  have hB (n : ℕ) : ‖ordinaryTaylorCoeffDot A₀ n‖≤C₀*K₀^n ∧
      ‖ordinaryTaylorCoeffDot w₀ n‖≤C₀*K₀^n := hAtoms d hd P b a ha n
  have hA (t : ℝ) (ht : t∈Ioo (-s) s) : AnalyticAt ℝ A₀ t ∧ AnalyticAt ℝ w₀ t := by
    have hClock : a*t∈Ioo (-S) S := by
      apply abs_lt.mp
      rw [abs_mul,abs_of_nonneg ha.1]
      exact ((mul_le_of_le_one_left (abs_nonneg _) ha.2).trans_lt (abs_lt.mpr ht)).trans_le hsS
    have h := hAnal (a*t) hClock
    exact oneParamContractedAtoms_analytic_dot D.R U v b a t h.1 h.2.1 h.2.2
  refine ⟨hB,?_⟩
  intro t ht
  exact ⟨oneParamActualGeomSeries_on_fixed_interval_dot A₀ s C₀ K₀ hs hC₀ hK₀ hsK
      (fun y hy=>(hA y hy).1) (fun n=>(hB n).1) t ht,
    oneParamActualGeomSeries_on_fixed_interval_dot w₀ s C₀ K₀ hs hC₀ hK₀ hsK
      (fun y hy=>(hA y hy).2) (fun n=>(hB n).2) t ht⟩

end Actual

#check oneParamContractedAdjointAtomDot
#print axioms oneParamContractedAdjointAtomDot
#check oneParamContractedRightBodyAtomDot
#print axioms oneParamContractedRightBodyAtomDot
#check OneParamThreeFieldGeomDatumDot
#print axioms OneParamThreeFieldGeomDatumDot
#check oneParamSignedContractedAtoms_all_ranks_geometric_dot
#print axioms oneParamSignedContractedAtoms_all_ranks_geometric_dot
#check oneParamContractedAtoms_analytic_dot
#print axioms oneParamContractedAtoms_analytic_dot
#check oneParamActualGeomSeries_on_fixed_interval_dot
#print axioms oneParamActualGeomSeries_on_fixed_interval_dot
#check oneParamActualHeldFamily_signedAtoms_series_dot
#print axioms oneParamActualHeldFamily_signedAtoms_series_dot

end Wigner.Supplement51.Parametric
