module
public import WignerSupplementOneParameterActualUnitScalarPrincipleDot
public import WignerSupplementGenericActualUniformModulatedUnitaryDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Set Filter Metric MeasureTheory MeasureTheory.Measure Flandrin.Graph Wigner.SupplementPV
open WignerPaperISteinStreet
open scoped Topology ContDiff ENNReal BigOperators

section Haar
variable {G E X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G]
  (C : PaperLocalAnalyticGroupChartDot G E) (μ : Measure G)

/-- The author's exact unit-amplitude Haar scalar principle for
an arbitrary finite-dimensional real compact parameter family. A common positive compact
output window S and compact input window T are constructed
before all profile seminorms. The true analytic identity tube
supplies the actual support translation into T. The actual
right-Haar regular representation gives the modulated norm
through the representation theorem just proved, and the
existing finite left-vs-right compact Haar comparison transfers
both scalar masses to the original Haar measure.

All profiles, sparse finite masks, and arbitrary real modulation
are literal. No assumption of a scalar estimate, no ambient
matrix representation, and no uniform rank premise remain.
The parameter is arbitrary finite-dimensional real normed X, as in the printed theorem. -/
theorem oneParamGenericActualLine_unitScalarPrinciple_dot :
    PaperUnitLineScalarPrinciple C μ X := by
  intro hμ K g hK hg
  let : IsHaarMeasure μ := hμ
  let : SigmaFinite μ := inferInstance
  let : IsFiniteMeasureOnCompacts μ.inv := generalStreet_inv_finiteOnCompacts_dot μ
  let : SigmaFinite μ.inv := inferInstance
  let U := oneParamRawRightUnitaryDot μ.inv
  obtain ⟨r₁,hr₁,_,hOp⟩ :=
    oneParamGenericActualLine_uniformModulatedUnitaryOperator_dot (H:=RawL2Dot μ.inv) C g K hK hg
  obtain ⟨S,hS,hSn⟩ := exists_compact_mem_nhds (1:G)
  obtain ⟨V,hV,hVn⟩ := exists_compact_mem_nhds (1:G)
  obtain ⟨R,hR,hTube⟩ := oneParamActualLine_identity_tube_dot C K hK g hg V hVn
  let r₀ := min r₁ (R/2)
  have hr₀ : 0<r₀ := lt_min hr₁ (div_pos hR zero_lt_two)
  let T := (fun p : G×G=>p.1*p.2) '' (S×ˢ V)
  have hT : IsCompact T := (hS.prod hV).image (continuous_fst.mul continuous_snd)
  have hSp : μ S≠0 :=
    (measure_pos_of_nonempty_interior μ ⟨1,mem_interior_iff_mem_nhds.mpr hSn⟩).ne'
  have htr : ∀ u∈K,∀ h∈S,∀ t : ℝ,|t|≤2*r₀→h*g u t∈T := by
    intro u hu h hh t ht
    have hrR : r₀≤R/2 := min_le_right _ _
    have htR : |t|≤R := ht.trans (by linarith)
    exact ⟨(h,g u t),⟨hh,hTube u hu t htR⟩,rfl⟩
  refine ⟨S,T,⟨hS.isClosed.measurableSet,hT.isClosed.measurableSet,hSp,
    hS.measure_lt_top.ne,hT.measure_lt_top.ne⟩,r₀,hr₀,htr,?_⟩
  obtain ⟨c,_,hc,_,hOut,_⟩ := generalStreet_haar_inv_local_compare_dot μ S hS
  obtain ⟨_,d,_,hd,_,hIn⟩ := generalStreet_haar_inv_local_compare_dot μ T hT
  intro J
  obtain ⟨B,hB,hNorm⟩ := hOp J
  let L := Real.sqrt ((c*d).toReal*B^2)
  refine ⟨L,Real.sqrt_nonneg _,?_⟩
  intro u hu r hr hrr s ψ hψ a f hf hSupp hMass
  let k := generalLineProfileDot r s ψ a (fun _=>1)
  let hk := generalLineProfile_integrable_dot r hr s ψ hψ a (fun _=>1) continuous_const
  have hsum : Continuous (fun t : ℝ=>∑ i∈s,(scale r i:ℂ)⁻¹*ψ i (t/scale r i)) :=
    continuous_finsetSum s (fun i hi=>continuous_const.mul
      ((hψ i hi).smooth.continuous.comp (continuous_id.div_const _)))
  have hchar : Continuous (shiftCharacterDot a) :=
    continuous_iff_continuousAt.mpr (fun t=>(char_hasDeriv a t).continuousAt)
  have hkm : Measurable k :=
    (((continuous_const : Continuous (fun _ : ℝ=>(1:ℂ))).mul hsum).mul hchar).measurable
  have hBound : ‖oneParamUnitaryAtomDot U (g u) (hg.continuous u hu) 1 k hk‖≤B :=
    hNorm U u hu r hr (hrr.trans (min_le_left _ _)) s ψ hψ a
  have hRight (F : G→ℂ) (hF : Measurable F) (hFS : Function.support F⊆T)
      (hFI : localL2MassDot (μ.inv.restrict T) F ≠ (⊤ : ℝ≥0∞)) :
      localL2MassDot (μ.inv.restrict S) (localScalarTranslationDot volume (g u) k F)≤
        ENNReal.ofReal (B^2)*localL2MassDot (μ.inv.restrict T) F :=
    oneParamRawRightScalar_window_bound_dot μ.inv (g u) (hg.continuous u hu)
      k hkm hk S T hT hB hBound F hF hFS hFI
  exact oneParamLocalScalarBound_compare_measures_dot hc hd hOut hIn hRight f hf hSupp hMass

end Haar

section Printed
variable {G E H X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The exact printed one-axis representation inequality with
an arbitrary smoothly varying amplitude on an arbitrary finite-dimensional compact real
parameter family, as the author's existing checked amplitude
transfer with the new actual unit scalar principle. This is the original finite-dimensional compact parameter scope, with no scalar input hypothesis. -/
theorem oneParamGenericActualLine_weightedRepresentation_dot
    (C : PaperLocalAnalyticGroupChartDot G E) (μ : Measure G) (hμ : μ.IsHaarMeasure)
    (π : G→H≃ₗᵢ[ℂ]H) (hmul : ∀ a b x,π (a*b) x=π a (π b x))
    (hπ : ∀ x,Continuous (fun a=>π a x))
    (K : Set X) (hK : IsCompact K) (g : X→ℝ→G) (A : X→ℝ→ℂ)
    (hg : PaperAnalyticGroupFamilyDot C K g)
    (hA : ∀ u∈K,ContDiffAt ℝ ∞ (Function.uncurry A) (u,0)) :
    ∃ r₀ : ℝ,0<r₀ ∧ ∀ J : ℕ→ℝ,∃ M : ℝ,0≤M ∧
      ∀ u∈K,∀ r : ℝ,0<r → r≤r₀→
      ∀ (s : Finset ℕ) (ψ : ℕ→ℝ→ℂ),
        (∀ i∈s,PaperDyadicBumpDot J (ψ i))→∀ (a : ℝ) (x : H),
        Integrable (fun t=>generalLineProfileDot r s ψ a (A u) t • π (g u t) x) volume ∧
        ‖representationIntegralDot volume π (g u)
          (generalLineProfileDot r s ψ a (A u)) x‖≤M*‖x‖ :=
  paper_analytic_line_from_unit C μ hμ (oneParamGenericActualLine_unitScalarPrinciple_dot C μ)
    π hmul hπ K hK g A hg hA

end Printed

#check oneParamGenericActualLine_unitScalarPrinciple_dot
#print axioms oneParamGenericActualLine_unitScalarPrinciple_dot
#check oneParamGenericActualLine_weightedRepresentation_dot
#print axioms oneParamGenericActualLine_weightedRepresentation_dot

end Wigner.Supplement51.Parametric
