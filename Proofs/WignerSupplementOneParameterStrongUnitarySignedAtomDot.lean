module
public import WignerSupplementOneParameterActualUniformLiteralReserveTVDot
public import WignerSteinStreetOrderedVectorKernelDot
public import WignerSteinStreetActualScalarProfileBoundsDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open MeasureTheory Filter Complex Set WignerPaperISteinStreet Wigner.SupplementPV
open scoped ENNReal InnerProductSpace ComplexConjugate BigOperators

section Action
variable {G H : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Strongly continuous actual unitary action, expressed through
the continuous linear maps needed by the native vectorwise
Bochner kernel. Surjectivity follows from the true group inverse.
No operator-norm continuity or pointwise L² representative is used. -/
structure OneParamStrongUnitaryActionDot (G H : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  act : G→H→L[ℂ]H
  one : ∀ x,act 1 x=x
  mul : ∀ a b x,act (a*b) x=act a (act b x)
  norm_map : ∀ a x,‖act a x‖=‖x‖
  strong : ∀ x,Continuous (fun a=>act a x)

namespace OneParamStrongUnitaryActionDot

/-- The literal representation in the manuscript. Its identity
law follows from the given multiplication and actual injectivity
of the unitary equivalence. -/
def ofRepresentation (π : G→H≃ₗᵢ[ℂ]H)
    (hmul : ∀ a b x,π (a*b) x=π a (π b x))
    (hπ : ∀ x,Continuous (fun a=>π a x)) :
    OneParamStrongUnitaryActionDot G H where
  act a := (π a).toContinuousLinearEquiv.toContinuousLinearMap
  one x := by
    change π 1 x=x
    apply (π 1).injective
    simpa only [one_mul] using (hmul 1 1 x).symm
  mul := hmul
  norm_map := fun a x=>(π a).norm_map x
  strong := hπ

theorem inner_map (U : OneParamStrongUnitaryActionDot G H) (a : G) (x y : H) :
    ⟪U.act a x,U.act a y⟫_ℂ=⟪x,y⟫_ℂ := by
  let L : H→ₗᵢ[ℂ]H := { toLinearMap := (U.act a).toLinearMap, norm_map' := U.norm_map a }
  exact L.inner_map_map x y

theorem adjoint_act (U : OneParamStrongUnitaryActionDot G H) (a : G) :
    (U.act a).adjoint=U.act a⁻¹ := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left]
  have h : U.act a (U.act a⁻¹ f)=f := by
    rw [←U.mul,mul_inv_cancel,U.one]
  calc
    _=⟪U.act a (U.act a⁻¹ f),U.act a x⟫_ℂ :=
      congrArg (fun v=>⟪v,U.act a x⟫_ℂ) h.symm
    _=⟪U.act a⁻¹ f,x⟫_ℂ := U.inner_map a _ _

/-- Actual scalar matrix coefficient used in the bounded continuous
group test. This applies to arbitrary Hilbert dimension. -/
def coefficient (U : OneParamStrongUnitaryActionDot G H) (v x : H) (a : G) : ℂ :=
  ⟪v,U.act a x⟫_ℂ

theorem coefficient_continuous (U : OneParamStrongUnitaryActionDot G H) (v x : H) :
    Continuous (U.coefficient v x) :=
  continuous_const.inner (U.strong x)

theorem coefficient_bound (U : OneParamStrongUnitaryActionDot G H) (v x : H) (a : G) :
    ‖U.coefficient v x a‖≤‖v‖*‖x‖ := by
  unfold coefficient
  exact (norm_inner_le_norm _ _).trans_eq (by rw [U.norm_map])

end OneParamStrongUnitaryActionDot
end Action

/-- Positive sign retains the literal profile. Negative sign
conjugates the profile, not the real parameter. This is the
same sign convention as the actual intrinsic word factors. -/
def oneParamSignedScalarProfileDot (b : Bool) (ψ : ℝ→ℂ) (t : ℝ) : ℂ :=
  if b then ψ t else conj (ψ t)

theorem oneParamSignedScalarProfile_integrable_dot (b : Bool) {ψ : ℝ→ℂ}
    (hψ : Integrable ψ volume) :
    Integrable (oneParamSignedScalarProfileDot b ψ) volume := by
  cases b
  · exact Complex.conjCLE.toContinuousLinearMap.integrable_comp hψ
  · exact hψ

theorem oneParamSignedScalarProfile_good_dot {A : ℝ} {ψ : ℝ→ℂ}
    (hψ : ScalarCancellationProfileDot 3 A ψ) (b : Bool) :
    ScalarCancellationProfileDot 3 A (oneParamSignedScalarProfileDot b ψ) := by
  cases b
  · exact hψ.conj
  · exact hψ

section Atom
variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : OneParamStrongUnitaryActionDot G H) (g : ℝ→G) (hg : Continuous g)

include hg in
theorem oneParamSignedScaledFactor_continuous_dot (b : Bool) (r : ℝ) :
    Continuous (fun t : ℝ=>oneParamSignedLineFactorDot g (b,r*t)) := by
  have h : Continuous (fun t : ℝ=>g (r*t)) := hg.comp (continuous_const.mul continuous_id)
  cases b
  · exact h.inv
  · exact h

/-- Native vectorwise signed atom. Each profile is integrated
against the actual strong unitary action. -/
def oneParamSignedUnitaryAtomKernelDot (b : Bool) (r : ℝ) (ψ : ℝ→ℂ)
    (hψ : Integrable ψ volume) : VectorKernelDot (volume : Measure ℝ) H where
  weight := oneParamSignedScalarProfileDot b ψ
  action t := U.act (oneParamSignedLineFactorDot g (b,r*t))
  integrable_weight := oneParamSignedScalarProfile_integrable_dot b hψ
  stronglyMeasurable_apply x := ((U.strong x).comp
    (oneParamSignedScaledFactor_continuous_dot g hg b r)).aestronglyMeasurable
  contractive t x := (U.norm_map (oneParamSignedLineFactorDot g (b,r*t)) x).le

theorem oneParamSignedUnitaryAtomKernel_continuous_dot (b : Bool) (r : ℝ) (ψ : ℝ→ℂ)
    (hψ : Integrable ψ volume) (x : H) :
    Continuous (fun t=>(oneParamSignedUnitaryAtomKernelDot U g hg b r ψ hψ).action t x) :=
  (U.strong x).comp (oneParamSignedScaledFactor_continuous_dot g hg b r)

def oneParamUnitaryAtomDot (r : ℝ) (ψ : ℝ→ℂ) (hψ : Integrable ψ volume) : H→L[ℂ]H :=
  integratedKernelDot (oneParamSignedUnitaryAtomKernelDot U g hg true r ψ hψ)

theorem oneParamUnitaryAtom_apply_dot (r : ℝ) (ψ : ℝ→ℂ)
    (hψ : Integrable ψ volume) (x : H) :
    oneParamUnitaryAtomDot U g hg r ψ hψ x=
      ∫ t,ψ t • U.act (g (r*t)) x :=
  rfl

theorem oneParamUnitaryAtom_norm_dot {A : ℝ} (hA : 0≤A) (r : ℝ)
    (ψ : ℝ→ℂ) (hψ : ScalarCancellationProfileDot 3 A ψ) :
    ‖oneParamUnitaryAtomDot U g hg r ψ hψ.integrable‖≤6*A := by
  exact (integratedKernel_norm_bound_dot
    (oneParamSignedUnitaryAtomKernelDot U g hg true r ψ hψ.integrable)).trans
      ((hψ.mass_bound (by norm_num) hA).trans_eq (by ring))

theorem oneParamSignedUnitaryAtom_integrated_dot (b : Bool) (r : ℝ) (ψ : ℝ→ℂ)
    (hψ : Integrable ψ volume) :
    integratedKernelDot (oneParamSignedUnitaryAtomKernelDot U g hg b r ψ hψ)=
      if b then oneParamUnitaryAtomDot U g hg r ψ hψ
      else (oneParamUnitaryAtomDot U g hg r ψ hψ).adjoint := by
  cases b
  · let K := oneParamSignedUnitaryAtomKernelDot U g hg true r ψ hψ
    let L := oneParamSignedUnitaryAtomKernelDot U g hg false r ψ hψ
    have hAdj (t : ℝ) : (K.action t).adjoint=L.action t :=
      U.adjoint_act (g (r*t))
    have hM (x : H) : AEStronglyMeasurable (fun t=>(K.action t).adjoint x) volume := by
      simp only [hAdj]
      exact L.stronglyMeasurable_apply x
    have hC (t : ℝ) (x : H) : ‖(K.action t).adjoint x‖≤‖x‖ := by
      rw [hAdj]
      exact L.contractive t x
    change integratedKernelDot L=(integratedKernelDot K).adjoint
    rw [integratedKernel_adjoint_dot K hM hC]
    apply ContinuousLinearMap.ext
    intro x
    rw [integratedKernel_apply_dot,integratedKernel_apply_dot]
    apply integral_congr_ae
    filter_upwards with t
    change conj (K.weight t) • L.action t x=conj (K.weight t) • (K.action t).adjoint x
    rw [hAdj]
  · rfl

/-- Exact physical curve/clock substitution before any norm
estimate. Proof evidence for integrability cannot change the
literal integrated operator. -/
theorem oneParamUnitaryAtom_clock_congr_dot (g' : ℝ→G) (hg' : Continuous g')
    (r r' : ℝ) (ψ : ℝ→ℂ) (hψ : Integrable ψ volume)
    (hArg : ∀ t,g (r*t)=g' (r'*t)) :
    oneParamUnitaryAtomDot U g hg r ψ hψ=oneParamUnitaryAtomDot U g' hg' r' ψ hψ := by
  apply ContinuousLinearMap.ext
  intro x
  rw [oneParamUnitaryAtom_apply_dot,oneParamUnitaryAtom_apply_dot]
  apply integral_congr_ae
  filter_upwards with t
  rw [hArg]

end Atom

#check OneParamStrongUnitaryActionDot
#print axioms OneParamStrongUnitaryActionDot
#check OneParamStrongUnitaryActionDot.ofRepresentation
#print axioms OneParamStrongUnitaryActionDot.ofRepresentation
#check OneParamStrongUnitaryActionDot.inner_map
#print axioms OneParamStrongUnitaryActionDot.inner_map
#check OneParamStrongUnitaryActionDot.adjoint_act
#print axioms OneParamStrongUnitaryActionDot.adjoint_act
#check OneParamStrongUnitaryActionDot.coefficient
#print axioms OneParamStrongUnitaryActionDot.coefficient
#check OneParamStrongUnitaryActionDot.coefficient_continuous
#print axioms OneParamStrongUnitaryActionDot.coefficient_continuous
#check OneParamStrongUnitaryActionDot.coefficient_bound
#print axioms OneParamStrongUnitaryActionDot.coefficient_bound
#check oneParamSignedScalarProfileDot
#print axioms oneParamSignedScalarProfileDot
#check oneParamSignedScalarProfile_integrable_dot
#print axioms oneParamSignedScalarProfile_integrable_dot
#check oneParamSignedScalarProfile_good_dot
#print axioms oneParamSignedScalarProfile_good_dot
#check oneParamSignedScaledFactor_continuous_dot
#print axioms oneParamSignedScaledFactor_continuous_dot
#check oneParamSignedUnitaryAtomKernelDot
#print axioms oneParamSignedUnitaryAtomKernelDot
#check oneParamSignedUnitaryAtomKernel_continuous_dot
#print axioms oneParamSignedUnitaryAtomKernel_continuous_dot
#check oneParamUnitaryAtomDot
#print axioms oneParamUnitaryAtomDot
#check oneParamUnitaryAtom_apply_dot
#print axioms oneParamUnitaryAtom_apply_dot
#check oneParamUnitaryAtom_norm_dot
#print axioms oneParamUnitaryAtom_norm_dot
#check oneParamSignedUnitaryAtom_integrated_dot
#print axioms oneParamSignedUnitaryAtom_integrated_dot
#check oneParamUnitaryAtom_clock_congr_dot
#print axioms oneParamUnitaryAtom_clock_congr_dot

end Wigner.Supplement51.Parametric
