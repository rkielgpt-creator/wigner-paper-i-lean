module
public import WignerSupplementOneParameterActualHeldAdjointAnalyticCollarDot
public import WignerSupplementOneParameterActualNormalizedBodyGeomDot
public import WignerSupplementOneParameterActualSelectedPureWordCoordinateDot
public import WignerSupplementActualAdjointUniformGeometricDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Finset Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology ContDiff BigOperators Ring

/-- A fixed numerical-rank analytic coefficient family. This
contains every actual normalized inverse-adjoint field with the
same bracket and radial coefficient caps. Its data are checked
for the actual field below. It lets the existing generic
coefficient recurrence theorem choose its constants once for
the entire family, not separately for each actual frame. -/
structure OneParamRadialAdjointGeomDatumDot (d : ℕ) (H C K : ℝ) where
  bracket : (Fin d→ℝ)→L[ℝ](Fin d→ℝ)→L[ℝ](Fin d→ℝ)
  radial : ℝ→Fin d→ℝ
  U : ℝ→(Fin d→ℝ)→L[ℝ](Fin d→ℝ)
  bracket_bound : ‖bracket‖≤H
  radial_bound : ∀ n : ℕ,‖ordinaryTaylorCoeffDot radial n‖≤C*K^n
  recurrence : FormalRadialAdjointDot (forgetContinuousBracketDot bracket)
    (ordinaryTaylorCoeffDot radial) (fun n=>(ordinaryTaylorCoeffDot U n).toLinearMap)
  analytic_U : AnalyticAt ℝ U 0
  origin_U : U 0=1

/-- Uniform geometric actual ordinary coefficients of both
inverse and forward adjoint for all numerical ranks at most
the fixed ambient rank. Use the existing generic actual radial
recurrence and actual inverse coefficient estimates, with the
entire fixed-rank subtype as parameter; then take finite maxima
across ranks. There is no rank continuity assumption. -/
theorem oneParamRadialAdjointGeom_all_ranks_dot (m : ℕ) {H C K : ℝ}
    (hH : 0≤H) (hC : 0≤C) (hK : 1≤K) :
    ∃ A B : ℝ,0≤A ∧ 1≤B ∧ ∀ d≤m,∀ P : OneParamRadialAdjointGeomDatumDot d H C K,
      ∀ n : ℕ,‖ordinaryTaylorCoeffDot P.U n‖≤A*B^n ∧
        ‖ordinaryTaylorCoeffDot (fun t=>Ring.inverse (P.U t)) n‖≤A*B^n := by
  classical
  have hEach (d : Fin (m+1)) : ∃ A B : ℝ,0≤A ∧ 1≤B ∧
      ∀ P : OneParamRadialAdjointGeomDatumDot d.val H C K,∀ n : ℕ,
        ‖ordinaryTaylorCoeffDot P.U n‖≤A*B^n ∧
        ‖ordinaryTaylorCoeffDot (fun t=>Ring.inverse (P.U t)) n‖≤A*B^n := by
    let P := OneParamRadialAdjointGeomDatumDot d.val H C K
    let U := fun z : P=>z.U
    have hU := paperAdjointCoeff_geometric_of_actualRecurrence_dot
      (fun z : P=>z.bracket) (fun z : P=>z.radial) U H C K hH hC hK
      (fun z=>z.bracket_bound) (fun z=>z.radial_bound) (fun z=>z.recurrence)
    have hInv := paperActualInverse_uniform_geometric_dot U (fun z=>z.analytic_U)
      (fun z=>z.origin_U) ContinuousLinearMap.norm_id_le hU
    obtain ⟨C₁,K₁,hC₁,hK₁,h₁⟩ := hU
    obtain ⟨C₂,K₂,hC₂,hK₂,h₂⟩ := hInv
    let A := max C₁ C₂
    let B := max K₁ K₂
    have hA : 0≤A := hC₁.trans (le_max_left _ _)
    refine ⟨A,B,hA,hK₁.trans (le_max_left _ _),?_⟩
    intro z n
    exact ⟨(h₁ z n).trans (mul_le_mul (le_max_left _ _)
      (pow_le_pow_left₀ (zero_le_one.trans hK₁) (le_max_left _ _) _) (by positivity) hA),
      (h₂ z n).trans (mul_le_mul (le_max_right _ _)
      (pow_le_pow_left₀ (zero_le_one.trans hK₂) (le_max_right _ _) _) (by positivity) hA)⟩
  choose A B hA hB h using hEach
  let A₀ := ∑ d : Fin (m+1),A d
  let B₀ := 1+∑ d : Fin (m+1),B d
  have hA₀ : 0≤A₀ := Finset.sum_nonneg (fun d _=>hA d)
  have hBsum : 0≤∑ d : Fin (m+1),B d :=
    Finset.sum_nonneg (fun d _=>zero_le_one.trans (hB d))
  have hB₀ : 1≤B₀ := by dsimp only [B₀]; linarith
  refine ⟨A₀,B₀,hA₀,hB₀,?_⟩
  intro d hd P n
  let j : Fin (m+1) := ⟨d,Nat.lt_succ_of_le hd⟩
  have hAj : A j≤A₀ := Finset.single_le_sum (fun k _=>hA k) (Finset.mem_univ j)
  have hBj : B j≤B₀ := by
    have hj := Finset.single_le_sum (fun k _=>zero_le_one.trans (hB k)) (Finset.mem_univ j)
    dsimp only [B₀]
    linarith
  have hab := mul_le_mul hAj (pow_le_pow_left₀ (zero_le_one.trans (hB j)) hBj n)
    (pow_nonneg (zero_le_one.trans (hB j)) n) hA₀
  exact ⟨(h j P n).1.trans hab,(h j P n).2.trans hab⟩

section Actual
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ))
  (g : ℝ→ℝ→G)

/-- The genuine same-held-frame normalized body and both actual
normalized adjoints have uniform geometric ordinary Taylor
coefficients and true analyticity on a common real interval.
The constants depend only on the fixed selected analytic chart
cover and previous common field bounds, not on the actual
parameter, selected chart, scale, numerical rank or frame.
The inverse adjoint recurrence is the actual proved radial
ODE recurrence; the forward field is the actual inverse of
that field on a true identity germ. -/
theorem oneParamActualHeldFamily_allFields_geometric_dot
    (K : Set ℝ) (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g)
    (A : OneParamWordBodyChartCompactCoverDot
      (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap)
      (oneParamActualChartCoordinateBracketDot C e) K)
    (J : ℕ→ℝ) (T r : ℝ) (hr : 0<r) (hJ : ∀ n,0≤J n) :
    ∃ s C₀ R₀ : ℝ,0<s ∧ s≤r ∧ 0≤C₀ ∧ 1≤R₀ ∧
      ∀ u∈K,∀ p∈A.selected,∀ δ∈Icc (0:ℝ) 1,
        ∀ (F : oneParamWordPointFrameDot (A.chart p) δ u)
          (D : OneParamActualLineHeldFrameDataDot C e g (A.chart p) δ u F J T r),
        let v := oneParamNormalizedBodyInFrameDot (A.chart p) δ u F
        let U := fun t=>Ring.inverse (D.R t)
        (∀ t∈Ioo (-s) s,AnalyticAt ℝ v t ∧ AnalyticAt ℝ D.R t ∧ AnalyticAt ℝ U t) ∧
        ∀ n : ℕ,‖ordinaryTaylorCoeffDot v n‖≤C₀*R₀^n ∧
          ‖ordinaryTaylorCoeffDot D.R n‖≤C₀*R₀^n ∧
          ‖ordinaryTaylorCoeffDot U n‖≤C₀*R₀^n := by
  obtain ⟨s,hs,hsr,hAnal⟩ := oneParamActualHeldFamily_analytic_collar_dot C e g K hK hg r hr
  obtain ⟨C₁,K₁,hC₁,hK₁,hV⟩ := oneParamWordBodyChartCompact_normalizedBody_geometric_dot A
  let H := (m:ℝ)^2*J 0
  have hH : 0≤H := mul_nonneg (sq_nonneg _) (hJ 0)
  obtain ⟨C₂,K₂,hC₂,hK₂,hGeom⟩ :=
    oneParamRadialAdjointGeom_all_ranks_dot m hH hC₁ hK₁
  let C₀ := max C₁ C₂
  let R₀ := max K₁ K₂
  have hC₀ : 0≤C₀ := hC₁.trans (le_max_left _ _)
  refine ⟨s,C₀,R₀,hs,hsr,hC₀,hK₁.trans (le_max_left _ _),?_⟩
  intro u hu p hp δ hδ F D
  let v := oneParamNormalizedBodyInFrameDot (A.chart p) δ u F
  let U := fun t=>Ring.inverse (D.R t)
  let B := oneParamNormalizedFrameBilinearDot (A.chart p) δ u F
  let d := oneParamWordPointRankDot (A.chart p) δ u
  have hd : d≤m := oneParamFiniteSpanRank_le_fin_dot
    (oneParamWordBodyChartScaledColumnDot (A.chart p) δ u)
  have hb : ‖B‖≤H := by
    have h := oneParamFrameBilinearFromCoeffs_norm_le_dot
      (oneParamNormalizedBracketInFrameDot (A.chart p) δ u F) (hJ 0) D.bracket_bound
    exact h.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (show (d:ℝ)≤m by exact_mod_cast hd) 2) (hJ 0))
  have hZero : (0:ℝ)∈Ioo (-s) s := ⟨by linarith,hs⟩
  have ha := hAnal u hu (A.chart p) δ F J T D
  have hv : ContDiffAt ℝ ∞ v 0 := (ha 0 hZero).1.contDiffAt
  have hV' (n : ℕ) : ‖ordinaryTaylorCoeffDot v n‖≤C₁*K₁^n :=
    hV p hp δ hδ u D.parameter_near F n
  have hRad (n : ℕ) : ‖ordinaryTaylorCoeffDot (fun t : ℝ=>t • v t) n‖≤C₁*K₁^n := by
    cases n with
    | zero => simpa only [ordinaryTaylorCoeff_zero_dot,zero_smul,norm_zero,pow_zero,mul_one] using hC₁
    | succ n =>
      rw [oneParamOrdinaryTaylorCoeff_radial_succ_dot v hv n]
      exact (hV' n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK₁ (Nat.le_succ n)) hC₁)
  let P : OneParamRadialAdjointGeomDatumDot d H C₁ K₁ :=
    ⟨B,(fun t=>t • v t),U,hb,hRad,
      oneParamHeldFrame_actual_radial_adjoint_coeff_dot C e g (A.chart p) δ u F J T r D,
      (ha 0 hZero).2.2,D.inverse_zero⟩
  have hForward : (fun t=>Ring.inverse (U t))=ᶠ[𝓝 (0:ℝ)] D.R := by
    have h0 : (0:ℝ)∈Ioo (-r) r := ⟨by linarith,hr⟩
    filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht
    have hUnit : IsUnit (D.R t) :=
      ⟨⟨D.R t,Ring.inverse (D.R t),D.inverse_right t ht,D.inverse_left t ht⟩,rfl⟩
    exact Ring.inverse_inverse hUnit
  refine ⟨ha,?_⟩
  intro n
  have hG := hGeom d hd P n
  have hU : ‖ordinaryTaylorCoeffDot U n‖≤C₂*K₂^n := hG.1
  have hR : ‖ordinaryTaylorCoeffDot D.R n‖≤C₂*K₂^n := by
    rw [←ordinaryTaylorCoeff_congr_dot hForward n]
    exact hG.2
  have h₁ : C₁*K₁^n≤C₀*R₀^n :=
    mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (zero_le_one.trans hK₁) (le_max_left _ _) _)
      (by positivity) hC₀
  have h₂ : C₂*K₂^n≤C₀*R₀^n :=
    mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (zero_le_one.trans hK₂) (le_max_right _ _) _)
      (by positivity) hC₀
  exact ⟨(hV' n).trans h₁,hR.trans h₂,hU.trans h₂⟩

end Actual

#check OneParamRadialAdjointGeomDatumDot
#print axioms OneParamRadialAdjointGeomDatumDot
#check oneParamRadialAdjointGeom_all_ranks_dot
#print axioms oneParamRadialAdjointGeom_all_ranks_dot
#check oneParamActualHeldFamily_allFields_geometric_dot
#print axioms oneParamActualHeldFamily_allFields_geometric_dot

end Wigner.Supplement51.Parametric
