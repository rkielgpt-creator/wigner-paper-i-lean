module
public import WignerSupplementGeneralStreetActualRectangularTVDot
public import WignerSupplementGeneralRectangularActualFiberBadDot

@[expose] public section

/-! Uniform assembly of the actual general scalar smoothing
receiver from a geometry-only rectangular word family. All rank,
finite-word padding, analytic-fiber and uniform signed fine-path
data are explicit inputs; no scalar or operator estimate is a
hypothesis. The common block count and radius are chosen before
profile seminorms. The same true Gram polynomial controls the
whole family. The TV exponent and small-lambda threshold are
selected once from the actual compact analytic fiber theorem.
-/
noncomputable section
namespace Wigner.SupplementPV
open WignerPaperISteinStreet Wigner.SupplementPV.AnalyticWordControlDot
open Flandrin.Graph MeasureTheory MeasureTheory.Measure Set Metric Matrix
open scoped ENNReal ContDiff Matrix BigOperators
attribute [local instance] realPlaneHaar

abbrev GeneralStreetSmoothingParamDot (m : ℕ) := GeneralStreetInnerParamDot (2^m-1)

local instance generalStreetSmoothingHaarDot (m : ℕ) :
    IsAddHaarMeasure (volume : Measure (GeneralStreetSmoothingParamDot m)) :=
  generalStreetInnerHaarDot (2^m - 1)

section GeometryFamily

variable {G P Z : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- Exact actual geometry data needed for the two-parameter
scalar theorem. The parameter set can be a compact family of
finite analytic coefficient/column arrays: it does not have to
be a family of limit groups. Only the actual scale comparisons
are required to have the literal group-word realization stated
in the last field.

The m-block exponent selects 2^m−1 untouched inner blocks. The
intrinsic rank n is arbitrary; k counts genuine parameter
directions, all of norm at most one. There is no ambient full
rank assumption. -/
structure GeneralStreetUniformGeometryDot (g : ℝ×ℝ→G) (r₀ : ℝ) (m n k : ℕ) (P Z : Type*)
    [TopologicalSpace P] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] where
  positiveRadius : 0<r₀
  paramSet : Set P
  wordColumns : P→GeneralStreetSmoothingParamDot m→Matrix (Fin n) (Fin k) ℝ
  direction : Fin k→GeneralStreetSmoothingParamDot m
  directionNorm : ∀ j,‖direction j‖≤1
  entryBound : ℝ
  entryBound_nonneg : 0≤entryBound
  entrySmooth : ∀ p a b,ContDiff ℝ 1 (fun x=>wordColumns p x a b)
  entryValue : ∀ p∈paramSet,∀ x∈generalStreetInnerCubeDot (2^m-1),∀ a b,
    |wordColumns p x a b|≤entryBound
  entryDeriv : ∀ p∈paramSet,∀ x∈generalStreetInnerCubeDot (2^m-1),∀ a b j,
    |fderiv ℝ (fun x=>wordColumns p x a b) x (direction j)|≤entryBound
  determinantFamily : P→GeneralStreetSmoothingParamDot m→ℝ
  analyticDomain : Set (GeneralStreetSmoothingParamDot m)
  compactFiber : Set (P×GeneralStreetSmoothingParamDot m)
  compactFiber_closed : IsCompact compactFiber
  fiberInside : compactFiber⊆paramSet ×ˢ analyticDomain
  fiberCovers : paramSet ×ˢ generalStreetInnerCubeDot (2^m-1)⊆compactFiber
  domainOpen : IsOpen analyticDomain
  domainConnected : IsPreconnected analyticDomain
  determinantAnalytic : ∀ p∈paramSet,AnalyticOnNhd ℝ (determinantFamily p) analyticDomain
  determinantNonzero : ∀ p∈paramSet,∃ x∈analyticDomain,determinantFamily p x≠0
  determinantJetContinuous : ∀ (j : ℕ) (v : GeneralStreetSmoothingParamDot m) z,
    z∈compactFiber→ContinuousAt (fun z : P×GeneralStreetSmoothingParamDot m =>
      analyticLineDerivativeDot j (determinantFamily z.1) z.2 v) z
  determinantActual : ∀ p∈paramSet,∀ x∈generalStreetInnerCubeDot (2^m-1),
    determinantFamily p x=generalRectangularDetDot (wordColumns p) x
  speedBound : ℝ
  speedBound_nonneg : 0≤speedBound
  /-- Realize the actual physical path and the actual word
  derivatives in chart/ambient coordinates, for each pair.
  This field contains no test function, profile or scalar integral
  estimate. Both fine axes and both inverse orders are literal. -/
  realize : ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ i j : MaskIndex, ∀ axis flip : Bool,
    generalAOFineAxisDot axis (generalStreetAbsoluteIndexDot i) (generalStreetAbsoluteIndexDot j) →
    ∀ z∈closedBall (0:ReservedOtherParamDot) 3,∀ t∈closedBall (0:ℝ) 3,
    ∃ p∈paramSet,
      ∃ (Q : ℝ→GeneralStreetSmoothingParamDot m→Z)
        (V : ℝ→GeneralStreetSmoothingParamDot m→(Fin n→ℝ)→L[ℝ] Z)
        (u : ℝ→Fin n→ℝ) (decode : Z→GeneralStreetSpaceDot G),
      ContDiff ℝ 1 (Function.uncurry Q) ∧
      ContinuousOn decode (generalStreetEndpointImageDot Q) ∧
      (∀ x∈generalStreetInnerCubeDot (2^m-1),decode (Q 0 x)=generalStreetGroupMulDot
        (generalStreetActualReserveMotionDot g r i j flip axis z t 0)
        (generalStreetInnerWordDot g r i j flip (2^m-1) x)) ∧
      (∀ x∈generalStreetInnerCubeDot (2^m-1),decode (Q 1 x)=generalStreetGroupMulDot
        (generalStreetActualReserveMotionDot g r i j flip axis z t 1)
        (generalStreetInnerWordDot g r i j flip (2^m-1) x)) ∧
      (∀ s∈Icc (0:ℝ) 1,∀ x∈generalStreetInnerCubeDot (2^m-1),
        HasDerivAt (fun y=>Q y x) (V s x (u s)) s) ∧
      (∀ s∈Icc (0:ℝ) 1,∀ x∈generalStreetInnerCubeDot (2^m-1),∀ b,
        fderiv ℝ (Q s) x (direction b)=V s x (wordColumns p x *ᵥ Pi.single b 1)) ∧
      (∀ s∈Icc (0:ℝ) 1,‖u s‖≤speedBound*
        |generalStreetAxisScaleDot axis r i /
          max (generalStreetAxisScaleDot axis r i) (generalStreetAxisScaleDot axis r j)|)

end GeometryFamily

section UniformJoin
variable {G P Z : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace P] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- From the actual uniform word geometry, derive the precise
bounded-continuous reserved difference required by the general
scalar theorem. The only profile cost is the derived literal
product amplitude budget. D, the positive finite type exponent
from the actual analytic fiber, sets the one fine-ratio exponent
8D+1; the original scale ratio is used, with no gap-index error. -/
theorem generalStreetReservedDifference_of_uniformGeometry_dot
    (g : ℝ×ℝ→G) {r₀ : ℝ} {m n k : ℕ}
    (H : GeneralStreetUniformGeometryDot g r₀ m n k P Z) :
    GeneralStreetReservedDifferenceInputDot g := by
  let N : ℕ := 2^m-1
  let S := generalStreetInnerCubeDot N
  obtain ⟨K,hK,hCost⟩ := generalRectangularUniformFirstJet_cost_dot
    H.wordColumns H.paramSet S H.direction H.entryBound H.entryBound_nonneg
    H.entrySmooth H.entryValue H.entryDeriv
  obtain ⟨D,hD,«λ₀»,Cbad,«hλ₀»,«hλ₀1»,hCbad,hBad⟩ :=
    generalRectangularBad_of_actual_analyticFiber_dot H.wordColumns H.determinantFamily
      H.paramSet H.analyticDomain S H.compactFiber H.compactFiber_closed H.fiberInside
      H.fiberCovers H.domainOpen H.domainConnected H.determinantAnalytic
      H.determinantNonzero H.determinantJetContinuous H.determinantActual
  let U := H.speedBound
  have hU : 0≤U := H.speedBound_nonneg
  let V₀ := (volume S).toReal
  have hV₀ : 0≤V₀ := ENNReal.toReal_nonneg
  refine ⟨r₀,H.positiveRadius,?_⟩
  intro J
  let A := max 1 (paperDyadicBudgetDot J)
  have hA : 1≤A := le_max_left _ _
  have hBA : paperDyadicBudgetDot J≤A := le_max_right _ _
  let B := generalStreetInnerAmplitudeBudgetDot A N
  have hB : 1≤B := generalStreetInnerAmplitudeBudget_ge_one_dot hA N
  let C := (3*(k:ℝ)*B*K^2*U*V₀+2*B*(Cbad+V₀))*6
  have hC : 0≤C := by
    dsimp [C]
    have hK0 : 0≤K := zero_le_one.trans hK
    have hB0 : 0≤B := zero_le_one.trans hB
    positivity
  refine ⟨m,8*D+1,by omega,C,«λ₀»,hC,«hλ₀»,?_⟩
  intro r hr hrr s ψ χ hψ hχ i j axis flip hFine «λ» «hλ» hsmall hRatio f M hf hM hfB z hz t ht
  have «hλ1» : «λ»≤1 := hsmall.trans «hλ₀1»
  have hψi := generalStreetCancellationProfile_mono_dot
    (generalStreetPaperProfile_three_dot J (hψ i i.2)) hBA
  have hχi := generalStreetCancellationProfile_mono_dot
    (generalStreetPaperProfile_three_dot J (hχ i i.2)) hBA
  have hψj := generalStreetCancellationProfile_mono_dot
    (generalStreetPaperProfile_three_dot J (hψ j j.2)) hBA
  have hχj := generalStreetCancellationProfile_mono_dot
    (generalStreetPaperProfile_three_dot J (hχ j j.2)) hBA
  obtain ⟨p,hp,Q,V,u,decode,hQ,hDec,hDec₀,hDec₁,hPath,hColumns,hSpeed⟩ :=
    H.realize r hr hrr i j axis flip hFine z hz t ht
  have hSupp : tsupport (generalStreetInnerWeightDot r ψ χ i j flip N)⊆S :=
    generalStreetInnerWeight_support_dot (r:=r) hψi hχi hψj hχj flip N (by norm_num)
  have hNormalizedSpeed (a : ℝ) (ha : a∈Icc (0:ℝ) 1) :
      ‖u a‖≤U*«λ»^(8*D+1) := by
    have hh := hSpeed a ha
    rw [generalStreetAxisScale_fine_ratio_dot hr axis i j hFine] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hRatio hU)
  have hD1 (x : GeneralStreetSmoothingParamDot m) (hx : x∈S) (b : Fin k) :
      |fderiv ℝ (generalRectangularDetDot (H.wordColumns p)) x (H.direction b)|≤K :=
    (hCost p hp x hx b).1
  have hN0 (a : ℝ) (_ha : a∈Icc (0:ℝ) 1) (x : GeneralStreetSmoothingParamDot m) (hx : x∈S)
      (b : Fin k) : |generalRectangularAdjActionDot (H.wordColumns p x) (u a) b|≤K*‖u a‖ :=
    ((hCost p hp x hx b).2 (u a)).1
  have hN1 (a : ℝ) (_ha : a∈Icc (0:ℝ) 1) (x : GeneralStreetSmoothingParamDot m) (hx : x∈S)
      (b : Fin k) : |fderiv ℝ (fun x=>generalRectangularAdjActionDot (H.wordColumns p x) (u a) b)
        x (H.direction b)|≤K*‖u a‖ :=
    ((hCost p hp x hx b).2 (u a)).2
  have hTV := generalStreetReserveDifference_rectangularTV_dot g r ψ χ i j flip N axis z t hA
    hψi hχi hψj hχj Q V (H.wordColumns p) u H.direction decode hDec hDec₀ hDec₁
    D hD «hλ» «hλ1» hK hU hCbad hM hQ (H.entrySmooth p) H.directionNorm
    (fun a ha x hx=>hPath a ha x (hSupp hx))
    (fun a ha x hx b=>hColumns a ha x (hSupp hx) b)
    hD1 hN0 hN1 hNormalizedSpeed (hBad p hp «λ» «hλ» hsmall) f hf hfB
  exact hTV.trans_eq (by dsimp [C,B,V₀,S]; ring)

end UniformJoin

#print axioms generalStreetReservedDifference_of_uniformGeometry_dot

end Wigner.SupplementPV
