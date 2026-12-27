module
public import WignerSupplementGeneralStreetReserveCancellationDot

@[expose] public section

/-! Final logical join from the actual reserved-inner-word test
difference to the required general compact-window scalar estimate.
The geometry premise is stated solely on the genuine group word
and bounded continuous scalar tests. It is independent of Haar and
of the underlying Hilbert representation. No global operator
estimate is an input. -/
noncomputable section
namespace Wigner.SupplementPV
open WignerPaperISteinStreet Flandrin.Graph MeasureTheory MeasureTheory.Measure Set Metric
open scoped ENNReal BigOperators

/-- Explicit local-profile bound enlargement; all original
support, derivative and cancellation properties are unchanged. -/
theorem generalStreetLocalBump_mono_dot {f : ℝ→ℂ} {A B : ℝ} (h : LocalBump f A) (hAB : A≤B) :
    LocalBump f B := by
  rcases h with ⟨hs,hb,d,hd,hc,hdb⟩
  exact ⟨hs,fun t=>(hb t).trans hAB,d,hd,hc,fun t=>(hdb t).trans hAB⟩

/-- Literal nested dyadic scales are absolute scales with the
sum of the two integer indices. -/
theorem generalStreet_scale_add_dot (r : ℝ) (i j : ℕ) :
    scale (scale r i) j = scale r (i+j) := by
  simp only [scale,pow_add,mul_assoc]

theorem generalStreet_scale_fine_ratio_dot {r : ℝ} (hr : 0<r)
    (i j : ℕ) (hij : j ≤ i) :
    |scale r i / max (scale r i) (scale r j)| = (1/2:ℝ)^(Nat.dist i j) := by
  have hi := scale_pos hr i
  have hj := scale_pos hr j
  have hle : scale r i ≤ scale r j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij) hr.le
  have he : scale r i = scale r j*(1/2:ℝ)^(i-j) := by
    simp only [scale,mul_assoc,←pow_add,Nat.add_sub_of_le hij]
  rw [max_eq_right hle,abs_of_nonneg (div_nonneg hi.le hj.le),he,Nat.dist_eq_sub_of_le_right hij]
  field_simp [hj.ne']

def generalStreetAxisScaleDot (axis : Bool) (r : ℝ) (p : MaskIndex) : ℝ :=
  if axis then scale (scale r p.1) p.2 else scale r p.1

theorem generalStreetAxisScale_eq_absolute_dot (axis : Bool) (r : ℝ) (p : MaskIndex) :
    generalStreetAxisScaleDot axis r p = scale r
      (generalAOAxisCoordDot axis (generalStreetAbsoluteIndexDot p)) := by
  cases axis <;> simp [generalStreetAxisScaleDot,generalAOAxisCoordDot,
    generalStreetAbsoluteIndexDot,generalStreet_scale_add_dot]

/-- The geometric fine-ratio hypothesis is exactly the ratio of
the two actual atom argument scales; no gap-index substitution. -/
theorem generalStreetAxisScale_fine_ratio_dot {r : ℝ} (hr : 0<r)
    (axis : Bool) (i j : MaskIndex)
    (hFine : generalAOFineAxisDot axis (generalStreetAbsoluteIndexDot i) (generalStreetAbsoluteIndexDot j)) :
    |generalStreetAxisScaleDot axis r i /
      max (generalStreetAxisScaleDot axis r i) (generalStreetAxisScaleDot axis r j)| =
      (1/2:ℝ)^(Nat.dist (generalAOAxisCoordDot axis (generalStreetAbsoluteIndexDot i))
        (generalAOAxisCoordDot axis (generalStreetAbsoluteIndexDot j))) := by
  simp only [generalStreetAxisScale_eq_absolute_dot]
  exact generalStreet_scale_fine_ratio_dot hr _ _ hFine.1

theorem generalStreetCancellationProfile_mono_dot {r A B : ℝ} {f : ℝ→ℂ}
    (h : ScalarCancellationProfileDot r A f) (hAB : A≤B) :
    ScalarCancellationProfileDot r B f :=
  ⟨h.smooth,h.vanish,h.cancel,fun t=>(h.norm_bound t).trans hAB,
    fun t=>(h.deriv_bound t).trans hAB⟩

section Geometry
variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Remaining actual geometric smoothing target. The selected
positive word has 2^m blocks: one reserve, and 2^m−1 untouched
independent smoothing blocks. The maximum absolute dyadic
coordinate separation determines the fine axis, with the other
scale unconstrained. Tests are all bounded continuous functions
on the actual group with its two central translation coordinates. -/
def GeneralStreetReservedDifferenceInputDot (g : ℝ×ℝ→G) : Prop :=
  ∃ r₀ : ℝ, 0<r₀ ∧ ∀ J : ℕ→ℝ,
    ∃ m L : ℕ, 0<L ∧ ∃ C «λ₀» : ℝ, 0≤C ∧ 0<«λ₀» ∧
      ∀ r : ℝ, 0<r → r≤r₀ →
      ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex→ℝ→ℂ),
      (∀ p∈s, PaperDyadicBumpDot J (ψ p)) →
      (∀ p∈s, PaperDyadicBumpDot J (χ p)) →
      ∀ i j : ↥s, ∀ axis flip : Bool,
        generalAOFineAxisDot axis (generalStreetAbsoluteIndexDot i) (generalStreetAbsoluteIndexDot j) →
      ∀ «λ» : ℝ, 0<«λ» → «λ»≤«λ₀» →
      (1/2:ℝ)^(Nat.dist (generalAOAxisCoordDot axis (generalStreetAbsoluteIndexDot i))
        (generalAOAxisCoordDot axis (generalStreetAbsoluteIndexDot j))) ≤ «λ»^L →
      ∀ (f : GeneralStreetSpaceDot G→ℂ) M, Continuous f → 0≤M →
        (∀ a,‖f a‖≤M) →
        ∀ z∈closedBall (0:ReservedOtherParamDot) 3, ∀ t∈closedBall (0:ℝ) 3,
          ‖generalStreetReserveInnerCoeffDot g r ψ χ i j flip (2^m-1) axis f z t -
            generalStreetReserveInnerCoeffDot g r ψ χ i j flip (2^m-1) axis f z 0‖≤C*«λ»*M

end Geometry

section Assembly
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (ν : Measure G) [SigmaFinite ν] [IsMulRightInvariant ν] [IsFiniteMeasureOnCompacts ν]
  (g : ℝ×ℝ→G) (hg : Continuous g)

/-- The actual atom does not change when only a profile bound is
enlarged. Its weight and right action are literally identical;
proof witnesses of integrability are immaterial. -/
theorem generalStreetAtom_budget_irrel_dot (r : ℝ) (ψ χ : MaskIndex→ℝ→ℂ)
    (i : MaskIndex) {A B : ℝ}
    (hψ : LocalBump (ψ i) A) (hχ : LocalBump (χ i) A)
    (hψ' : LocalBump (ψ i) B) (hχ' : LocalBump (χ i) B) :
    generalStreetAtomDot ν g hg r ψ χ i hψ hχ =
      generalStreetAtomDot ν g hg r ψ χ i hψ' hχ' := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [generalStreetAtomDot,integratedKernel_apply_dot,generalStreetAtomKernelDot]

end Assembly

section Conclusion
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [SigmaFinite μ] [IsHaarMeasure μ]
  (g : ℝ×ℝ→G) (hg : Continuous g)

/-- The actual inner smoothing difference supplies the positive
word hypothesis of the exact two-axis Cotlar receiver. The power
conversion is just N+1=2^m; no smoothing parameter is changed. -/
theorem generalStreetFineWord_from_reserved_difference_dot
    (hGeom : GeneralStreetReservedDifferenceInputDot g) :
    GeneralStreetOrderedFineWordInputDot μ g hg := by
  let : IsFiniteMeasureOnCompacts μ.inv := generalStreet_inv_finiteOnCompacts_dot μ
  obtain ⟨r₀,hr₀,h⟩ := hGeom
  refine ⟨r₀,hr₀,?_⟩
  intro J
  obtain ⟨m,L,hL,C,«λ₀»,hC,«hλ₀»,hSmooth⟩ := h J
  let A₀ := paperDyadicBudgetDot J
  let A := max 1 A₀
  let V := (volume (closedBall (0:ReservedOtherParamDot) 3)).toReal
  let K := max 1 (C*(6*A)*A^7*V)
  have hA₀A : A₀≤A := le_max_right _ _
  have hA : 1≤A := le_max_left _ _
  have hK : 1≤K := le_max_left _ _
  refine ⟨m,L,hL,K,«λ₀»,hK,«hλ₀»,?_⟩
  intro r hr hrr s ψ χ hψ hχ
  dsimp only
  intro i j axis flip hFine «λ» «hλ» «hλλ» hRatio
  let p1 := (hψ i i.2).localBump
  let p2 := (hχ i i.2).localBump
  let p3 := (hψ j j.2).localBump
  let p4 := (hχ j j.2).localBump
  let p1' := generalStreetLocalBump_mono_dot p1 hA₀A
  let p2' := generalStreetLocalBump_mono_dot p2 hA₀A
  let p3' := generalStreetLocalBump_mono_dot p3 hA₀A
  let p4' := generalStreetLocalBump_mono_dot p4 hA₀A
  have h1 := generalStreetCancellationProfile_mono_dot
    (generalStreetPaperProfile_three_dot J (hψ i i.2)) hA₀A
  have h2 := generalStreetCancellationProfile_mono_dot
    (generalStreetPaperProfile_three_dot J (hχ i i.2)) hA₀A
  have h3 := generalStreetCancellationProfile_mono_dot
    (generalStreetPaperProfile_three_dot J (hψ j j.2)) hA₀A
  have h4 := generalStreetCancellationProfile_mono_dot
    (generalStreetPaperProfile_three_dot J (hχ j j.2)) hA₀A
  let N := 2^m-1
  have hm : 0 < (2:ℕ)^m := pow_pos (by norm_num) _
  have hN : N+1=2^m := by dsimp [N]; omega
  have hB := generalStreetPositiveWord_from_reserve_difference_dot μ.inv g hg r ψ χ
    i j p1' p2' p3' p4' flip N axis hA h1 h2 h3 h4 (mul_nonneg hC «hλ».le)
    (hSmooth r hr hrr s ψ χ hψ hχ i j axis flip hFine «λ» «hλ» «hλλ» hRatio)
  dsimp only at hB
  rw [hN,←generalStreetAtom_budget_irrel_dot μ.inv g hg r ψ χ i p1 p2 p1' p2',
    ←generalStreetAtom_budget_irrel_dot μ.inv g hg r ψ χ j p3 p4 p3' p4'] at hB
  exact hB.trans (calc
    C*«λ»*(6*A)*A^7*V = (C*(6*A)*A^7*V)*«λ» := by ring
    _ ≤ K*«λ» := mul_le_mul_of_nonneg_right (le_max_right _ _) «hλ».le)

include hg in
/-- Exact author scalar input, with the unresolved analytic
geometric test-difference statement explicitly named. -/
theorem generalStreetScalar_from_reserved_difference_dot
    (hGeom : GeneralStreetReservedDifferenceInputDot g) :
    ∃ S T : Set G, PaperHaarWindowsDot μ S T ∧ GeneralOrderedProductScalarInputDot μ S T g :=
  generalStreetOrderedScalar_from_fine_word_dot μ g hg
    (generalStreetFineWord_from_reserved_difference_dot μ g hg hGeom)

end Conclusion

#print axioms generalStreet_scale_add_dot
#print axioms generalStreetAxisScale_fine_ratio_dot
#print axioms generalStreetLocalBump_mono_dot
#print axioms generalStreetAtom_budget_irrel_dot
#print axioms generalStreetFineWord_from_reserved_difference_dot
#print axioms generalStreetScalar_from_reserved_difference_dot

end Wigner.SupplementPV
