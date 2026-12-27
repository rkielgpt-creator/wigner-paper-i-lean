module
public import WignerSupplementOneParameterActualUniformModulatedUnitaryDot
public import WignerSupplementGenericActualUniformActionCotlarDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Set Filter MeasureTheory Complex Flandrin.Graph WignerPaperISteinStreet Wigner.SupplementPV
open scoped ENNReal InnerProductSpace BigOperators ComplexConjugate

section Actual
variable {G E H X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (C : PaperLocalAnalyticGroupChartDot G E) (g : X→ℝ→G)

/-- Actual physical normalized finite dyadic line operator,
uniform for arbitrary real character frequency. Apply the true
unmodulated compact-family theorem to the actual central product
analytic group and lifted curve. Crucially, the strengthened
action quantifier chooses all constants BEFORE the actual
strongly continuous unitary action and character frequency.
The literal physical rescaling and character identities convert
back to the original operator without changing its measure,
curve, finite mask, or profiles. -/
theorem oneParamGenericActualLine_uniformModulatedUnitaryOperator_dot
    (K : Set X) (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g) :
    ∃ r₀ : ℝ,0<r₀ ∧ r₀≤1 ∧ ∀ J : ℕ→ℝ,∃ B : ℝ,0≤B ∧
      ∀ (U : OneParamStrongUnitaryActionDot G H),
      ∀ (u : X) (hu : u∈K),∀ (r : ℝ) (hr : 0<r),r≤r₀→
      ∀ (s : Finset ℕ) (ψ : ℕ→ℝ→ℂ) (hψ : ∀ i∈s,PaperDyadicBumpDot J (ψ i))
        (a : ℝ),
      let k := generalLineProfileDot r s ψ a (fun _=>1)
      let hk := generalLineProfile_integrable_dot r hr s ψ hψ a (fun _=>1) continuous_const
      ‖oneParamUnitaryAtomDot U (g u) (hg.continuous u hu) 1 k hk‖≤B := by
  let C' := oneParamCentralProductChartDot C
  let g' := oneParamCentralLineDot g
  have hg' : PaperAnalyticGroupFamilyDot C' K g' := oneParamCentralLine_family_dot C K g hg
  obtain ⟨r₀,hr₀,hr₁,h⟩ :=
    oneParamGenericActualLine_unitary_finiteAtomSum_uniformAction_dot (H:=H) C' g' K hK hg'
  refine ⟨r₀,hr₀,hr₁,?_⟩
  intro J
  obtain ⟨B,hB,hSum⟩ := h J
  refine ⟨B,hB,?_⟩
  intro U u hu r hr hrr s ψ hψ a
  let U' := U.centralCharacter a
  let k := generalLineProfileDot r s ψ a (fun _=>1)
  let hk := generalLineProfile_integrable_dot r hr s ψ hψ a (fun _=>1) continuous_const
  let k₀ := generalLineProfileDot r s ψ 0 (fun _=>1)
  let hk₀ := generalLineProfile_integrable_dot r hr s ψ hψ 0 (fun _=>1) continuous_const
  have hEq : oneParamUnitaryAtomDot U (g u) (hg.continuous u hu) 1 k hk=
      oneParamUnitaryAtomDot U' (g' u) (hg'.continuous u hu) 1 k₀ hk₀ := by
    apply ContinuousLinearMap.ext
    intro x
    rw [oneParamUnitaryAtom_apply_dot,oneParamUnitaryAtom_apply_dot]
    simp only [one_mul]
    exact (oneParamCentralCharacter_lineIntegral_dot U (g u) r s ψ a x).symm
  change ‖oneParamUnitaryAtomDot U (g u) (hg.continuous u hu) 1 k hk‖ ≤ B
  rw [hEq,oneParamUnitaryPhysicalProfile_eq_sum_dot U' (g' u) (hg'.continuous u hu) r hr s ψ hψ]
  exact hSum U' u hu r hr hrr s ψ hψ

/-- Direct unweighted modulated representation part of the
printed one-axis estimate, for any actual strongly continuous
unitary representation and compact arbitrary finite-dimensional parameter analytic
local group family. All selected dyadic terms and arbitrary
frequencies are literal, and the vector Bochner integrability
is included. Smooth amplitude transfer is separate. -/
theorem oneParamGenericActualLine_modulatedUnitRepresentation_dot
    (K : Set X) (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g)
    (π : G→H≃ₗᵢ[ℂ]H) (hmul : ∀ a b x,π (a*b) x=π a (π b x))
    (hπ : ∀ x,Continuous (fun a=>π a x)) :
    ∃ r₀ : ℝ,0<r₀ ∧ ∀ J : ℕ→ℝ,∃ B : ℝ,0≤B ∧
      ∀ u∈K,∀ r : ℝ,0<r → r≤r₀→
      ∀ (s : Finset ℕ) (ψ : ℕ→ℝ→ℂ),
      (∀ i∈s,PaperDyadicBumpDot J (ψ i))→∀ (a : ℝ) (x : H),
      Integrable (fun t=>generalLineProfileDot r s ψ a (fun _=>1) t • π (g u t) x) volume ∧
      ‖representationIntegralDot volume π (g u)
        (generalLineProfileDot r s ψ a (fun _=>1)) x‖≤B*‖x‖ := by
  obtain ⟨r₀,hr₀,_,h⟩ := oneParamGenericActualLine_uniformModulatedUnitaryOperator_dot (H:=H) C g K hK hg
  let U := OneParamStrongUnitaryActionDot.ofRepresentation π hmul hπ
  refine ⟨r₀,hr₀,?_⟩
  intro J
  obtain ⟨B,hB,hOp⟩ := h J
  refine ⟨B,hB,?_⟩
  intro u hu r hr hrr s ψ hψ a x
  let k := generalLineProfileDot r s ψ a (fun _=>1)
  let hk := generalLineProfile_integrable_dot r hr s ψ hψ a (fun _=>1) continuous_const
  let A := oneParamUnitaryAtomDot U (g u) (hg.continuous u hu) 1 k hk
  have hI := vectorKernelIntegrable_dot
    (oneParamSignedUnitaryAtomKernelDot U (g u) (hg.continuous u hu) true 1 k hk) x
  have hBound : ‖A x‖≤B*‖x‖ :=
    (A.le_opNorm x).trans (mul_le_mul_of_nonneg_right (hOp U u hu r hr hrr s ψ hψ a) (norm_nonneg _))
  refine ⟨?_,?_⟩
  · change Integrable (fun t=>k t • U.act (g u t) x) volume
    change Integrable (fun t=>k t • U.act (g u (1*t)) x) volume at hI
    simpa only [one_mul] using hI
  · change ‖∫ t,k t • U.act (g u t) x‖≤B*‖x‖
    change ‖oneParamUnitaryAtomDot U (g u) (hg.continuous u hu) 1 k hk x‖≤B*‖x‖ at hBound
    rw [oneParamUnitaryAtom_apply_dot] at hBound
    simpa only [one_mul] using hBound

end Actual

#check oneParamGenericActualLine_uniformModulatedUnitaryOperator_dot
#print axioms oneParamGenericActualLine_uniformModulatedUnitaryOperator_dot
#check oneParamGenericActualLine_modulatedUnitRepresentation_dot
#print axioms oneParamGenericActualLine_modulatedUnitRepresentation_dot

end Wigner.Supplement51.Parametric
