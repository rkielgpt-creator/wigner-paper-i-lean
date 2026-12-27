module
public import WignerSupplementGeneralStreetUniformGeometryDot
public import WignerSupplementGeneralRectangularLocalAnalyticColumnsDot

@[expose] public section

/-! The actual local compact analytic family is sufficient
for the uniform geometry input. The global column extension
is constructed only after its actual compact support cube is
known; it does not change the Gram or moving reconstruction
there. Relative joint jet continuity on the compact parameter
set is genuine full local continuity on its subtype times the
open analytic word domain. No metric on the coefficient-array
space, uniform ambient inverse, or operator estimate is assumed. -/
noncomputable section
namespace Wigner.SupplementPV
open WignerPaperISteinStreet Wigner.SupplementPV.AnalyticWordControlDot
open Flandrin.Graph Set Metric Filter Matrix
open scoped Topology ContDiff Matrix

variable {G P Z : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace P] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- Turn the actual compact local word family into the
literal geometric reserved difference input. All family
constants and the true positive block count are fixed before
the profile budget. This can be instantiated for each of the
two actual coordinate orders, with no index swap assumption. -/
theorem generalStreetReservedDifference_of_localCompactGeometry_dot
    (g : ℝ×ℝ→G) (r₀ : ℝ) (hr₀ : 0<r₀) (m n k : ℕ)
    (A : Set P) (hA : IsCompact A) (U : Set (GeneralStreetSmoothingParamDot m))
    (hU : IsOpen U) (hConn : IsPreconnected U)
    (hSU : generalStreetInnerCubeDot (2^m-1)⊆U)
    (W : P→GeneralStreetSmoothingParamDot m→Matrix (Fin n) (Fin k) ℝ)
    (D : P→GeneralStreetSmoothingParamDot m→ℝ)
    (v : Fin k→GeneralStreetSmoothingParamDot m) (hv : ∀ j,‖v j‖≤1)
    (hAnalyticW : ∀ p∈A,∀ a b,AnalyticOnNhd ℝ (fun x=>W p x a b) U)
    (hValue : ∀ a b,ContinuousOn (fun z : P×GeneralStreetSmoothingParamDot m=>W z.1 z.2 a b) (A×ˢU))
    (hLine : ∀ a b j,ContinuousOn (fun z : P×GeneralStreetSmoothingParamDot m=>
      deriv (fun t : ℝ=>W z.1 (z.2+t•v j) a b) 0) (A×ˢU))
    (hAnalyticD : ∀ p∈A,AnalyticOnNhd ℝ (D p) U)
    (hNonzero : ∀ p∈A,∃ x∈U,D p x≠0)
    (hDJet : ∀ (j : ℕ) (e : GeneralStreetSmoothingParamDot m),
      ContinuousOn (fun z : P×GeneralStreetSmoothingParamDot m=>
        analyticLineDerivativeDot j (D z.1) z.2 e) (A×ˢU))
    (hDet : ∀ p∈A,∀ x∈generalStreetInnerCubeDot (2^m-1),
      D p x=generalRectangularDetDot (W p) x)
    (U₀ : ℝ) (hU₀ : 0≤U₀)
    (hRealize : ∀ r : ℝ,0 < r → r ≤ r₀ → ∀ i j : MaskIndex,∀ axis flip : Bool,
      generalAOFineAxisDot axis (generalStreetAbsoluteIndexDot i) (generalStreetAbsoluteIndexDot j) →
      ∀ z∈closedBall (0:ReservedOtherParamDot) 3,∀ t∈closedBall (0:ℝ) 3,
      ∃ p∈A,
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
          fderiv ℝ (Q s) x (v b)=V s x (W p x *ᵥ Pi.single b 1)) ∧
        (∀ s∈Icc (0:ℝ) 1,‖u s‖≤U₀*
          |generalStreetAxisScaleDot axis r i /
            max (generalStreetAxisScaleDot axis r i) (generalStreetAxisScaleDot axis r j)|)) :
    GeneralStreetReservedDifferenceInputDot g := by
  let S := generalStreetInnerCubeDot (2^m-1)
  have hSub : A×ˢS⊆A×ˢU := fun z hz=>⟨hz.1,hSU hz.2⟩
  obtain ⟨W',B,hB,hSmooth,hSame,_,hBValue,hBDeriv⟩ :=
    generalRectangularLocalAnalyticColumns_extend_dot W A U 3 (by norm_num) hA hU hSU v hAnalyticW
      (fun a b=>(hValue a b).mono hSub) (fun a b j=>(hLine a b j).mono hSub)
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let phi : A×GeneralStreetSmoothingParamDot m→P×GeneralStreetSmoothingParamDot m :=
    fun z=>(z.1.val,z.2)
  have hphi : Continuous phi := (continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd
  have hJetA (j : ℕ) (e : GeneralStreetSmoothingParamDot m) (z : A×GeneralStreetSmoothingParamDot m)
      (hz : z∈(Set.univ : Set A)×ˢS) :
      ContinuousAt (fun y : A×GeneralStreetSmoothingParamDot m=>
        analyticLineDerivativeDot j (D y.1.val) y.2 e) z := by
    have hMap : MapsTo phi ((Set.univ : Set A)×ˢU) (A×ˢU) :=
      fun y hy=>⟨y.1.property,hy.2⟩
    have hC := (hDJet j e).comp hphi.continuousOn hMap
    have hN : (Set.univ : Set A)×ˢU∈𝓝 z :=
      (isOpen_univ.prod hU).mem_nhds ⟨mem_univ _,hSU hz.2⟩
    simpa only [Function.comp_def,phi] using hC.continuousAt hN
  let H : GeneralStreetUniformGeometryDot g r₀ m n k A Z :=
    { positiveRadius := hr₀
      paramSet := Set.univ
      wordColumns := fun p => W' p.val
      direction := v
      directionNorm := hv
      entryBound := B
      entryBound_nonneg := hB
      entrySmooth := fun p a b => hSmooth p.val a b
      entryValue := fun p _ x hx a b => hBValue p.val p.property x hx a b
      entryDeriv := fun p _ x hx a b j => hBDeriv p.val p.property x hx a b j
      determinantFamily := fun p => D p.val
      analyticDomain := U
      compactFiber := (Set.univ : Set A)×ˢS
      compactFiber_closed := isCompact_univ.prod (isCompact_closedBall _ _)
      fiberInside := fun z hz=>⟨hz.1,hSU hz.2⟩
      fiberCovers := fun _ hz=>hz
      domainOpen := hU
      domainConnected := hConn
      determinantAnalytic := fun p _ => hAnalyticD p.val p.property
      determinantNonzero := fun p _ => hNonzero p.val p.property
      determinantJetContinuous := hJetA
      determinantActual := by
        intro p _ x hx
        unfold generalRectangularDetDot
        rw [hSame p.val p.property x hx]
        exact hDet p.val p.property x hx
      speedBound := U₀
      speedBound_nonneg := hU₀
      realize := by
        intro r hr hrr i j axis flip hFine z hz t ht
        obtain ⟨p,hp,Q,V,u,decode,hQ,hDec,hDec₀,hDec₁,hPath,hColumns,hSpeed⟩ :=
          hRealize r hr hrr i j axis flip hFine z hz t ht
        refine ⟨⟨p,hp⟩,mem_univ _,Q,V,u,decode,hQ,hDec,hDec₀,hDec₁,hPath,?_,hSpeed⟩
        intro s hs x hx b
        change fderiv ℝ (Q s) x (v b)=V s x (W' p x *ᵥ Pi.single b 1)
        rw [hSame p hp x hx]
        exact hColumns s hs x hx b }
  exact generalStreetReservedDifference_of_uniformGeometry_dot g H

#print axioms generalStreetReservedDifference_of_localCompactGeometry_dot

end Wigner.SupplementPV
