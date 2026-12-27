module
public import WignerSupplementOneParameterActualIntrinsicMovingInsertionDot
public import WignerSupplementGeneralCompactVectorExtensionDot
public import SupplementGraphStripWindow
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Order.Filter.Finite

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Metric Wigner.SupplementPV
open scoped Topology ContDiff BigOperators

/-- The author's true compact tube lemma, with the free real line
replaced by an arbitrary normed free coordinate space. The same
generalized tube lemma yields one actual neighborhood before any
free word coordinates, including the zero-dimensional case. -/
theorem oneParamCompactNormedTube_dot {X Y : Type*} [TopologicalSpace X]
    [NormedAddCommGroup Y] (K : Set X) (hK : IsCompact K) (P : X×Y→Prop)
    (h : ∀ u∈K,∀ᶠ z in 𝓝 (u,(0:Y)),P z) :
    ∃ r : ℝ,0<r ∧ ∀ u∈K,∀ y : Y,‖y‖≤r→P (u,y) := by
  have ht : K ×ˢ ({0}:Set Y)⊆interior {z | P z} := by
    rintro ⟨u,y⟩ ⟨hu,hy⟩
    have hy' : y=0 := hy
    subst y
    exact mem_interior_iff_mem_nhds.mpr (h u hu)
  obtain ⟨A,B,_,hb,ha,hz,heb⟩ :=
    generalized_tube_lemma hK isCompact_singleton isOpen_interior ht
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (hb.mem_nhds (hz (mem_singleton _)))
  refine ⟨r/2,by positivity,?_⟩
  intro u hu y hy
  have hyB : y∈B := hB (Metric.mem_ball.mpr (by
    rw [dist_zero_right]
    exact hy.trans_lt (by linarith)))
  exact interior_subset (heb (show (u,y)∈A ×ˢ B from ⟨ha hu,hyB⟩))

section ChartPairs
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

/-- Actual local endpoint data at a genuine real coordinate point.
Both group factors and inverses, and their product and inverse,
lie in the true chart source; the actual factor and endpoint
chart expressions are analytic there and the *same* actual
insertion is analytic at its zero tangent argument. -/
structure OneParamActualEndpointPairAtDot {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a b : X→G) (x : X) : Prop where
  source_a : a x∈C.chart.source
  source_ai : (a x)⁻¹∈C.chart.source
  source_b : b x∈C.chart.source
  source_bi : (b x)⁻¹∈C.chart.source
  source_product : a x*b x∈C.chart.source
  source_product_inverse : (a x*b x)⁻¹∈C.chart.source
  analytic_a : AnalyticAt ℝ (fun y=>C.chart (a y)) x
  analytic_b : AnalyticAt ℝ (fun y=>C.chart (b y)) x
  analytic_product : AnalyticAt ℝ (fun y=>C.chart (a y*b y)) x
  insertion_analytic : AnalyticAt ℝ (oneParamActualInsertChartDot C (a x) (b x)) 0

/-- Any two actual group expressions through identity have the
complete true endpoint/insertion data on a neighborhood of their
common real analytic base point. Actual source membership follows
from actual group continuity, not a substituted matrix chart. -/
theorem oneParamActualEndpointPair_eventually_dot {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {a b : X→G} {x : X}
    (ha : OneParamChartAnalyticExprDot C a x) (hb : OneParamChartAnalyticExprDot C b x) :
    ∀ᶠ y in 𝓝 x,OneParamActualEndpointPairAtDot C a b y := by
  have hai := oneParamChartExpr_inv_dot C ha
  have hbi := oneParamChartExpr_inv_dot C hb
  have hab := oneParamChartExpr_mul_dot C ha hb
  have habi := oneParamChartExpr_inv_dot C hab
  have hTa : Tendsto a (𝓝 x) (𝓝 (1:G)) := by simpa only [ha.identity] using ha.continuous_at.tendsto
  have hTb : Tendsto b (𝓝 x) (𝓝 (1:G)) := by simpa only [hb.identity] using hb.continuous_at.tendsto
  have hPair : Tendsto (fun y : X=>(a y,b y)) (𝓝 x) (𝓝 ((1:G),(1:G))) := by
    rw [nhds_prod_eq]
    exact hTa.prodMk hTb
  filter_upwards [oneParamChartExpr_source_dot C ha,oneParamChartExpr_source_dot C hai,
    oneParamChartExpr_source_dot C hb,oneParamChartExpr_source_dot C hbi,
    oneParamChartExpr_source_dot C hab,oneParamChartExpr_source_dot C habi,
    ha.analytic.eventually_analyticAt,hb.analytic.eventually_analyticAt,hab.analytic.eventually_analyticAt,
    hPair.eventually (oneParamActualInsertChart_near_identity_analytic_dot C)] with y
      hsa hsai hsb hsbi hsab hsabi haa hba haba hIns
  exact ⟨hsa,hsai,hsb,hsbi,hsab,hsabi,haa,hba,haba,hIns⟩

/-- Pull back actual endpoint data along any true analytic map of
the free coordinate variables. Source validity and insertion at
the current group values are retained literally. -/
theorem oneParamActualEndpointPairAt_comp_dot {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a b : X→G} {f : Y→X} {y : Y}
    (h : OneParamActualEndpointPairAtDot C a b (f y))
    (hf : AnalyticAt ℝ f y) :
    OneParamActualEndpointPairAtDot C (a∘f) (b∘f) y :=
  ⟨h.source_a,h.source_ai,h.source_b,h.source_bi,h.source_product,h.source_product_inverse,
    h.analytic_a.comp hf,h.analytic_b.comp hf,h.analytic_product.comp hf,h.insertion_analytic⟩

end ChartPairs

section ActualWords
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (C : PaperLocalAnalyticGroupChartDot G E) (g : X→ℝ→G)


/-- True joint group tendency for the author's full compact
finite-dimensional parameter family. This is the same actual
local chart-inverse argument as the real-parameter line body,
but is independent of finite weighted generation or rank. -/
theorem oneParamActualFamily_group_tendsto_dot (K : Set X)
    (hg : PaperAnalyticGroupFamilyDot C K g) (u : X) (hu : u∈K) :
    Tendsto (fun z : X×ℝ=>g z.1 z.2) (𝓝 (u,0)) (𝓝 (1:G)) := by
  let H := fun z : X×ℝ=>C.chart (g z.1 z.2)
  have hH₀ : H (u,0)=0 := by simp [H,hg.identity u hu,C.chart_one]
  obtain ⟨htar,hInv⟩ := paper_chart_identity C
  have hA : AnalyticAt ℝ H (u,0) := hg.analytic u hu
  have ht := hA.continuousAt.tendsto
  rw [hH₀] at ht
  have hComp := (C.chart.continuousAt_symm htar).tendsto.comp ht
  rw [hInv] at hComp
  apply hComp.congr'
  filter_upwards [hg.chartLocal u hu] with z hz
  exact C.chart.left_inv hz


/-- Literal finite signed word of actual line values, parameter
first and actual physical times in the free coordinate vector.
No coordinate multiplication is substituted for the group product. -/
def oneParamActualLineCoordinateWordDot {N : ℕ} (w : List (Bool×Fin N)) (z : X×(Fin N→ℝ)) : G :=
  oneParamSignedLineWordDot (g z.1) (oneParamCoordinateWordTimesDot w z.2)

/-- One actual physical line coordinate, at each compact parameter,
is a real analytic chart expression through true group identity.
The required actual group continuity at the joint base follows
from its original analytic chart and actual local source. -/
theorem oneParamActualLineCoordinateAtom_expr_dot {N : ℕ} (K : Set X)
    (hg : PaperAnalyticGroupFamilyDot C K g) (u : X) (hu : u∈K) (i : Fin N) :
    OneParamChartAnalyticExprDot C (fun z : X×(Fin N→ℝ)=>g z.1 (z.2 i)) (u,0) := by
  let Y := X×(Fin N→ℝ)
  let P : Y→L[ℝ](X×ℝ) :=
    (ContinuousLinearMap.fst ℝ X (Fin N→ℝ)).prod
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ X (Fin N→ℝ)))
  have hP : P (u,(0:Fin N→ℝ))=(u,0) := rfl
  have hPt : Tendsto P (𝓝 (u,(0:Fin N→ℝ))) (𝓝 (u,(0:ℝ))) := by
    exact P.continuous.continuousAt.tendsto
  have hA : AnalyticAt ℝ (fun z : X×ℝ=>C.chart (g z.1 z.2)) (P (u,0)) := by
    rw [hP]
    exact hg.analytic u hu
  have hAnal : AnalyticAt ℝ (fun z : Y=>C.chart (g z.1 (z.2 i))) (u,0) :=
    hA.compContinuousLinearMap (u:=P)
  have ht : Tendsto (fun z : Y=>g z.1 (z.2 i)) (𝓝 (u,0)) (𝓝 (1:G)) :=
    (oneParamActualFamily_group_tendsto_dot C g K hg u hu).comp hPt
  have h₀ : g u ((0:Fin N→ℝ) i)=1 := hg.identity u hu
  have hc : ContinuousAt (fun z : Y=>g z.1 (z.2 i)) (u,0) := by
    change Tendsto _ _ (𝓝 (g u ((0:Fin N→ℝ) i)))
    rw [h₀]
    exact ht
  exact ⟨h₀,hc,hAnal⟩

/-- Every literal finite signed word is a true analytic local
group expression through identity at each actual parameter. This
is induction on the physical ordered product and its literal
group inverses, using the same local chart. -/
theorem oneParamActualLineCoordinateWord_expr_dot {N : ℕ} (K : Set X)
    (hg : PaperAnalyticGroupFamilyDot C K g) (u : X) (hu : u∈K)
    (w : List (Bool×Fin N)) :
    OneParamChartAnalyticExprDot C (oneParamActualLineCoordinateWordDot g w) (u,0) := by
  induction w with
  | nil =>
    change OneParamChartAnalyticExprDot C (fun _ : X×(Fin N→ℝ)=>(1:G)) (u,0)
    exact ⟨rfl,continuousAt_const,analyticAt_const⟩
  | cons a w ih =>
    let h := fun z : X×(Fin N→ℝ)=>oneParamSignedLineFactorDot (g z.1) (a.1,z.2 a.2)
    have hA : OneParamChartAnalyticExprDot C h (u,0) := by
      rcases a with ⟨b,i⟩
      cases b with
      | false => exact oneParamChartExpr_inv_dot C (oneParamActualLineCoordinateAtom_expr_dot C g K hg u hu i)
      | true => exact oneParamActualLineCoordinateAtom_expr_dot C g K hg u hu i
    change OneParamChartAnalyticExprDot C (fun z=>h z*oneParamActualLineCoordinateWordDot g w z) (u,0)
    exact oneParamChartExpr_mul_dot C hA ih

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- At each fixed parameter, the actual group-valued ordered
word is continuous in all free times (even outside its chart
collar). This is useful for the compact physical decoder. -/
theorem oneParamActualLineCoordinateWord_continuous_slice_dot {N : ℕ}
    (u : X) (hu : Continuous (g u)) (w : List (Bool×Fin N)) :
    Continuous (fun x : Fin N→ℝ=>oneParamActualLineCoordinateWordDot g w (u,x)) := by
  induction w with
  | nil =>
    change Continuous (fun _ : Fin N→ℝ=>(1:G))
    exact continuous_const
  | cons a w ih =>
    let h := fun z : Fin N→ℝ=>oneParamSignedLineFactorDot (g u) (a.1,z a.2)
    have hc : Continuous h := by
      rcases a with ⟨b,i⟩
      cases b with
      | false => exact (hu.comp (continuous_apply i)).inv
      | true => exact hu.comp (continuous_apply i)
    change Continuous (fun z : Fin N→ℝ=>h z*oneParamActualLineCoordinateWordDot g w (u,z))
    exact hc.mul ih

/-- One compact common physical time-vector collar for the actual
two word expressions, their genuine source/inverse memberships,
actual chart product, and insertion at their actual endpoint
values. This is uniform in the compact finite-dimensional parameter and all
free word coordinates. Any finitely many word shapes are covered
by the subsequent finite-family version. -/
theorem oneParamActualLine_word_pair_compact_collar_dot {N : ℕ} (K : Set X)
    (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g)
    (pre suf : List (Bool×Fin N)) :
    ∃ r : ℝ,0<r ∧ ∀ u∈K,∀ y : Fin N→ℝ,‖y‖≤r→
      OneParamActualEndpointPairAtDot C (oneParamActualLineCoordinateWordDot g pre)
        (oneParamActualLineCoordinateWordDot g suf) (u,y) :=
  oneParamCompactNormedTube_dot K hK _
    (fun u hu=>oneParamActualEndpointPair_eventually_dot C
      (oneParamActualLineCoordinateWord_expr_dot C g K hg u hu pre)
      (oneParamActualLineCoordinateWord_expr_dot C g K hg u hu suf))

/-- The same compact collar can be chosen for any fixed finite
family of actual word pairs, as required when selecting an
original-generator chart and finite word signature. No uniform
group rank or faithful representation is assumed. -/
theorem oneParamActualLine_finite_word_pair_compact_collar_dot {N : ℕ} {I : Type*} [Fintype I]
    (K : Set X) (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g)
    (pre suf : I→List (Bool×Fin N)) :
    ∃ r : ℝ,0<r ∧ ∀ u∈K,∀ y : Fin N→ℝ,‖y‖≤r→∀ i : I,
      OneParamActualEndpointPairAtDot C (oneParamActualLineCoordinateWordDot g (pre i))
        (oneParamActualLineCoordinateWordDot g (suf i)) (u,y) := by
  classical
  apply oneParamCompactNormedTube_dot K hK (fun z : X×(Fin N→ℝ)=>∀ i : I,
    OneParamActualEndpointPairAtDot C (oneParamActualLineCoordinateWordDot g (pre i))
      (oneParamActualLineCoordinateWordDot g (suf i)) z)
  intro u hu
  have h : ∀ᶠ z in 𝓝 (u,(0:Fin N→ℝ)),∀ i∈(Finset.univ:Finset I),
      OneParamActualEndpointPairAtDot C (oneParamActualLineCoordinateWordDot g (pre i))
        (oneParamActualLineCoordinateWordDot g (suf i)) z := by
    apply (Filter.eventually_all_finset Finset.univ).mpr
    intro i _
    exact oneParamActualEndpointPair_eventually_dot C
      (oneParamActualLineCoordinateWord_expr_dot C g K hg u hu (pre i))
      (oneParamActualLineCoordinateWord_expr_dot C g K hg u hu (suf i))
  exact h.mono (fun z hz i=>hz i (Finset.mem_univ _))

/-- Arbitrary fixed scales in [0,1] are true affine time changes
of the physical leaf coordinates. They keep the actual point
inside the same compact physical collar, and the true group
pair chart/insert data pull back analytically. -/
theorem oneParamActualLine_scaled_word_pair_collar_dot {N : ℕ} {K : Set X}
    (pre suf : List (Bool×Fin N)) {r : ℝ} (hr : 0<r)
    (hCollar : ∀ u∈K,∀ y : Fin N→ℝ,‖y‖≤r→
      OneParamActualEndpointPairAtDot C (oneParamActualLineCoordinateWordDot g pre)
        (oneParamActualLineCoordinateWordDot g suf) (u,y))
    (u : X) (hu : u∈K) (d : Fin N→ℝ) (hd : ∀ i,d i∈Icc (0:ℝ) 1)
    (x : Fin N→ℝ) (hx : ‖x‖≤r) :
    OneParamActualEndpointPairAtDot C
      (fun y : Fin N→ℝ=>oneParamActualLineCoordinateWordDot g pre (u,fun i=>d i*y i))
      (fun y : Fin N→ℝ=>oneParamActualLineCoordinateWordDot g suf (u,fun i=>d i*y i)) x := by
  let f := fun y : Fin N→ℝ=>(u,fun i=>d i*y i)
  have hf : AnalyticAt ℝ f x := analyticAt_const.prod (analyticAt_const.mul analyticAt_id)
  have hNorm : ‖(fun i=>d i*x i : Fin N→ℝ)‖≤r := by
    apply (pi_norm_le_iff_of_nonneg hr.le).mpr
    intro i
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hd i).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hd i).2).trans ((norm_le_pi_norm x i).trans hx)
  exact oneParamActualEndpointPairAt_comp_dot C (f := f) (y := x) (hCollar u hu _ hNorm) hf

end ActualWords

section Decoder
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

/-- The actual chart's inverse is a true compact endpoint decoder.
There is no need for a global faithful linear embedding or an
ambient inverse norm. Only the genuine source is used; the image
is a compact subset of the actual chart target. -/
theorem oneParamActualChart_compact_decoder_dot {X : Type*} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (f : X→G) (hf : ContinuousOn f K)
    (hSrc : ∀ x∈K,f x∈C.chart.source) :
    let Q := fun x=>C.chart (f x)
    IsCompact (Q '' K) ∧ Q '' K⊆C.chart.target ∧
      ContinuousOn C.chart.symm (Q '' K) ∧ ∀ x∈K,C.chart.symm (Q x)=f x := by
  let Q := fun x=>C.chart (f x)
  have hQ : ContinuousOn Q K := C.chart.continuousOn.comp hf hSrc
  have hTar : Q '' K⊆C.chart.target := by
    rintro y ⟨x,hx,rfl⟩
    exact C.chart.map_source (hSrc x hx)
  exact ⟨hK.image_of_continuousOn hQ,hTar,C.chart.continuousOn_symm.mono hTar,
    fun x hx=>C.chart.left_inv (hSrc x hx)⟩

/-- The actual compact endpoint chart may be made globally C¹ by
the already proved Crossed compact-vector extension, preserving
all its *germ* derivatives on the actual compact set. The very
same actual compact image and true chart inverse decoder persist.
No differentiability or conditioning of the decoder is required. -/
theorem oneParamActualChart_compact_endpoint_extension_dot {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (K U : Set X) (hK : IsCompact K) (hU : IsOpen U) (hKU : K⊆U)
    (f : X→G) (hf : ContinuousOn f K) (hSrc : ∀ x∈K,f x∈C.chart.source)
    (hA : ∀ x∈U,AnalyticAt ℝ (fun y=>C.chart (f y)) x) :
    let Q := fun x=>C.chart (f x)
    ∃ Q' : X→E,ContDiff ℝ 1 Q' ∧
      (∀ x∈K,Q'=ᶠ[𝓝 x]Q) ∧ (∀ x∈K,fderiv ℝ Q' x=fderiv ℝ Q x) ∧
      IsCompact (Q' '' K) ∧ Q' '' K⊆C.chart.target ∧
      ContinuousOn C.chart.symm (Q' '' K) ∧ ∀ x∈K,C.chart.symm (Q' x)=f x := by
  let Q := fun x=>C.chart (f x)
  have hQ : ContDiffOn ℝ 1 Q U :=
    fun x hx=>((hA x hx).contDiffAt.of_le (by simp : (1:ℕ∞ω)≤∞)).contDiffWithinAt
  obtain ⟨Q',hQs,hGerm,hEq,hD⟩ :=
    WignerPaperISteinStreet.generalCompactLocalContDiffOne_extend_dot K U hK hU hKU Q hQ
  obtain ⟨hComp,hTar,hDec,hInv⟩ := oneParamActualChart_compact_decoder_dot C K hK f hf hSrc
  have hImage : Q' '' K=Q '' K := Set.image_congr hEq
  refine ⟨Q',hQs,hGerm,hD,?_,?_,?_,?_⟩
  · rw [hImage]; exact hComp
  · rw [hImage]; exact hTar
  · rw [hImage]; exact hDec
  · intro x hx
    rw [hEq x hx]
    exact hInv x hx

end Decoder

#check oneParamCompactNormedTube_dot
#print axioms oneParamCompactNormedTube_dot
#check OneParamActualEndpointPairAtDot
#print axioms OneParamActualEndpointPairAtDot
#check oneParamActualEndpointPair_eventually_dot
#print axioms oneParamActualEndpointPair_eventually_dot
#check oneParamActualEndpointPairAt_comp_dot
#print axioms oneParamActualEndpointPairAt_comp_dot
#check oneParamActualFamily_group_tendsto_dot
#print axioms oneParamActualFamily_group_tendsto_dot
#check oneParamActualLineCoordinateWordDot
#print axioms oneParamActualLineCoordinateWordDot
#check oneParamActualLineCoordinateAtom_expr_dot
#print axioms oneParamActualLineCoordinateAtom_expr_dot
#check oneParamActualLineCoordinateWord_expr_dot
#print axioms oneParamActualLineCoordinateWord_expr_dot
#check oneParamActualLineCoordinateWord_continuous_slice_dot
#print axioms oneParamActualLineCoordinateWord_continuous_slice_dot
#check oneParamActualLine_word_pair_compact_collar_dot
#print axioms oneParamActualLine_word_pair_compact_collar_dot
#check oneParamActualLine_finite_word_pair_compact_collar_dot
#print axioms oneParamActualLine_finite_word_pair_compact_collar_dot
#check oneParamActualLine_scaled_word_pair_collar_dot
#print axioms oneParamActualLine_scaled_word_pair_collar_dot
#check oneParamActualChart_compact_decoder_dot
#print axioms oneParamActualChart_compact_decoder_dot
#check oneParamActualChart_compact_endpoint_extension_dot
#print axioms oneParamActualChart_compact_endpoint_extension_dot

end Wigner.Supplement51.Parametric
