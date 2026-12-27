module
public import WignerSupplementOneParameterActualIntrinsicFixedMeshDegreeReserveCountDot
public import WignerSupplementOneParameterActualIntrinsicCanonicalPositiveGramDot
public import WignerSupplementOneParameterActualNormalizedBodyGeomDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Metric MeasureTheory Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology BigOperators

/-- The true physical curve at one fixed original parameter.
The dummy real parameter is deliberately constant. No compactness
or uniformity in the original parameter space is replaced by
compactness of this dummy parameter. It only permits reuse of
the existing actual pointwise held-frame and group identities. -/
def oneParamFreezeActualFamilyDot {G X : Type*} (g : X→ℝ→G) (u : X) : ℝ→ℝ→G :=
  fun _ t=>g u t

section Frozen
variable {G E X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  (C : PaperLocalAnalyticGroupChartDot G E)

omit [FiniteDimensional ℝ X] in
/-- Actual analytic local chart hypotheses for the frozen
physical curve. This is the restriction of the original jointly
analytic group family along the constant original-parameter
affine slice, not a newly chosen analytic radius. -/
theorem oneParamFreezeActualFamily_analytic_dot
    (K : Set X) (g : X→ℝ→G) (hg : PaperAnalyticGroupFamilyDot C K g)
    (u : X) (hu : u∈K) :
    PaperAnalyticGroupFamilyDot C (Set.univ : Set ℝ) (oneParamFreezeActualFamilyDot g u) := by
  refine ⟨fun _ _=>hg.identity u hu,fun _ _=>hg.continuous u hu,?_,?_⟩
  · intro p _
    have hL : AnalyticAt ℝ (fun z : ℝ×ℝ=>(u,z.2)) (p,0) :=
      analyticAt_const.prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt (p,0))
    exact (hg.analytic u hu).comp (f := fun z : ℝ×ℝ => (u,z.2)) (x := (p,0)) hL
  · intro p _
    have hT : Tendsto (fun z : ℝ×ℝ=>(u,z.2)) (𝓝 (p,(0:ℝ))) (𝓝 (u,(0:ℝ))) :=
      (continuous_const.prodMk continuous_snd).continuousAt
    exact hT.eventually (hg.chartLocal u hu)

end Frozen

section Held
variable {G E X I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [Fintype I]
  (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ))
  (g : X→ℝ→G) (K : Set X)

/-- Indexed genuine frozen pointwise held-family interface for
the actual arbitrary-dimensional parameter construction.
The finite original chart tags and fixed finite original-word
sets are supplied by the parameter-local analytic finite
generation construction, and the actual pointwise data use
exactly those selected sets. The common J,T,r are explicit
before every physical u and scale δ. None of these uniform
facts is inferred by applying a separate existential one-real
parameter theorem at each u.

A later actual construction must provide the complete data,
including true physical Ad reconstruction, inverse and body jets.
This interface itself asserts no existence or scalar theorem. -/
structure OneParamIndexedFrozenHeldFamilyDot where
  tag : K→I
  words : I→Finset OneParamBracketWordDot
  chart : (u : K)→OneParamWordBodyChartDot
    (oneParamLineBodyCoordinateDot C (oneParamFreezeActualFamilyDot g u.val) e.toContinuousLinearMap)
    0 (oneParamActualChartCoordinateBracketDot C e)
  selected_eq : ∀ u : K,(chart u).table.indices=words (tag u)
  J : ℕ→ℝ
  T : ℝ
  r : ℝ
  time_pos : 0<T
  radius_pos : 0<r
  radius_le_time : r≤T
  time_le_chart : ∀ u : K,T≤(chart u).radius
  jet_nonnegative : ∀ n,0≤J n
  held : ∀ (u : K) (δ : ℝ),δ∈Icc (0:ℝ) 1→
    ∃ F : oneParamWordPointFrameDot (chart u) δ 0,
      Nonempty (OneParamActualLineHeldFrameDataDot C e (oneParamFreezeActualFamilyDot g u.val)
        (chart u) δ 0 F J T r)

variable {C e g K}

/-- Deterministic global maximum of all finite selected original
word degrees, fixed before the common mesh and physical clock. -/
def OneParamIndexedFrozenHeldFamilyDot.meshDegree
    (P : OneParamIndexedFrozenHeldFamilyDot (I:=I) C e g K) : ℕ :=
  (Finset.univ : Finset I).sup (fun i=>(P.words i).sup oneParamBracketWordDegreeDot)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
theorem OneParamIndexedFrozenHeldFamilyDot.degree_le
    (P : OneParamIndexedFrozenHeldFamilyDot (I:=I) C e g K)
    (u : K) (w : (P.chart u).table.indices) :
    oneParamBracketWordDegreeDot w.1≤P.meshDegree := by
  have hw : w.1∈P.words (P.tag u) := by rw [←P.selected_eq u]; exact w.property
  exact (Finset.le_sup (f:=oneParamBracketWordDegreeDot) hw).trans
    (Finset.le_sup (f:=fun i=>(P.words i).sup oneParamBracketWordDegreeDot)
      (Finset.mem_univ (P.tag u)))

/-- Uniform finite number of original words, without assuming
constant rank or selected-word cardinality across chart tags. -/
def OneParamIndexedFrozenHeldFamilyDot.wordCount
    (P : OneParamIndexedFrozenHeldFamilyDot (I:=I) C e g K) : ℕ :=
  ∑ i : I,(P.words i).card

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
theorem OneParamIndexedFrozenHeldFamilyDot.wordCount_le
    (P : OneParamIndexedFrozenHeldFamilyDot (I:=I) C e g K) (u : K) :
    Fintype.card (P.chart u).table.indices≤P.wordCount := by
  rw [Fintype.card_coe,P.selected_eq u]
  exact Finset.single_le_sum (fun i _=>Nat.zero_le (P.words i).card) (Finset.mem_univ (P.tag u))

/-- Genuine uniform scalar time-coefficient geometry for the
actual indexed frozen charts. This is a separate required input
to the downstream receiver and must be constructed from the
original compact parameter analytic coefficient functions on
common collars. It is not a consequence of separate pointwise
analytic existence or merely of all-order smoothness. -/
structure OneParamIndexedFrozenCoeffGeometryDot
    (P : OneParamIndexedFrozenHeldFamilyDot (I:=I) C e g K) where
  C₀ : ℝ
  K₀ : ℝ
  nonnegative : 0≤C₀
  geometric : 1≤K₀
  bound : ∀ (u : K) (δ : ℝ),δ∈Icc (0:ℝ) 1→
    ∀ (k : (P.chart u).table.indices) (n : ℕ),
      ‖ordinaryTaylorCoeffDot (fun t : ℝ=>(P.chart u).coeff k δ t 0) n‖≤C₀*K₀^n

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
/-- From the genuine common scalar time coefficient bound,
derive the common actual normalized held-body coefficient
bound. Only the actual maximal-frame coordinates bounded by
one are used, with the frame held fixed in every differentiation.
The finite count is uniform before all original parameters,
scales, generated ranks and Taylor orders. -/
theorem OneParamIndexedFrozenCoeffGeometryDot.normalizedBody_bound
    (P : OneParamIndexedFrozenHeldFamilyDot (I:=I) C e g K)
    (Q : OneParamIndexedFrozenCoeffGeometryDot P)
    (u : K) (δ : ℝ) (hδ : δ∈Icc (0:ℝ) 1)
    (F : oneParamWordPointFrameDot (P.chart u) δ 0) (n : ℕ) :
    ‖ordinaryTaylorCoeffDot (oneParamNormalizedBodyInFrameDot (P.chart u) δ 0 F) n‖≤
      (P.wordCount:ℝ)*Q.C₀*Q.K₀^n := by
  let A := P.chart u
  have hx : |(0:ℝ)-0|≤A.radius := by simpa only [sub_self,abs_zero] using A.radius_pos.le
  rw [oneParamNormalizedBodyInFrame_timeCoeff_exact_dot A δ 0 F hδ hx n]
  simp only [sub_self]
  have hM : 0≤Q.C₀*Q.K₀^n :=
    mul_nonneg Q.nonnegative (pow_nonneg (zero_le_one.trans Q.geometric) _)
  calc
    _≤∑ k : A.table.indices,
      ‖ordinaryTaylorCoeffDot (fun t : ℝ=>A.coeff k δ t 0) n • F.coord k‖ := norm_sum_le _ _
    _≤∑ _k : A.table.indices,Q.C₀*Q.K₀^n := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (F.coord_bound k)).trans (Q.bound u δ hδ k n)
    _=(Fintype.card A.table.indices:ℝ)*(Q.C₀*Q.K₀^n) := by simp [nsmul_eq_mul]
    _≤(P.wordCount:ℝ)*(Q.C₀*Q.K₀^n) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast P.wordCount_le u) hM
    _=_ := by ring

end Held

#check oneParamFreezeActualFamilyDot
#print axioms oneParamFreezeActualFamilyDot
#check oneParamFreezeActualFamily_analytic_dot
#print axioms oneParamFreezeActualFamily_analytic_dot
#check OneParamIndexedFrozenHeldFamilyDot
#print axioms OneParamIndexedFrozenHeldFamilyDot
#check OneParamIndexedFrozenHeldFamilyDot.meshDegree
#print axioms OneParamIndexedFrozenHeldFamilyDot.meshDegree
#check OneParamIndexedFrozenHeldFamilyDot.degree_le
#print axioms OneParamIndexedFrozenHeldFamilyDot.degree_le
#check OneParamIndexedFrozenHeldFamilyDot.wordCount
#print axioms OneParamIndexedFrozenHeldFamilyDot.wordCount
#check OneParamIndexedFrozenHeldFamilyDot.wordCount_le
#print axioms OneParamIndexedFrozenHeldFamilyDot.wordCount_le
#check OneParamIndexedFrozenCoeffGeometryDot
#print axioms OneParamIndexedFrozenCoeffGeometryDot
#check OneParamIndexedFrozenCoeffGeometryDot.normalizedBody_bound
#print axioms OneParamIndexedFrozenCoeffGeometryDot.normalizedBody_bound

end Wigner.Supplement51.Parametric
