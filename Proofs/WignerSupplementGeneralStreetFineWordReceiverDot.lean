module
public import WignerSupplementGeneralStreetRawMaskDot
public import WignerSupplementGeneralFineAxisCotlarReceiverDot
public import WignerSupplementGeneralAnalyticGroupInterfaceDot
public import WignerSteinStreetActualScalarProfileBoundsDot

@[expose] public section

/-! The exact downstream receiver for a general two-parameter
small-fine-ratio positive-word estimate. The input is a bound for
one positive alternating word of two separately cancelling atoms,
not a bound for a finite array or a scalar integral operator.
The actual finite array follows by the generic Cotlar receiver,
literal counted Fubini, right-Haar regular action and local compact
left/right Haar comparison. The native StreetMask.modulate then
restores arbitrary independent characters. Applying the same
theorem to coordinate reversal treats the other scale ordering. -/
noncomputable section
namespace Wigner.SupplementPV

open MeasureTheory MeasureTheory.Measure Set Metric Flandrin.Graph WignerPaperISteinStreet
open scoped ENNReal ContDiff BigOperators

section AtomMass
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (ν : Measure G) [SigmaFinite ν] [IsMulRightInvariant ν] [IsFiniteMeasureOnCompacts ν]
  (g : ℝ×ℝ → G) (hg : Continuous g) (r : ℝ)
  (J : ℕ → ℝ) (ψ χ : MaskIndex → ℝ → ℂ)

/-- Radius three is used only for the absolute mass estimate, so
there is no endpoint issue at the actual annulus boundary two. -/
theorem generalStreetPaperProfile_three_dot {f : ℝ→ℂ} (h : PaperDyadicBumpDot J f) :
    ScalarCancellationProfileDot 3 (paperDyadicBudgetDot J) f := by
  refine ⟨h.smooth,?_,h.cancel,h.localBump.bound,?_⟩
  · intro t ht
    exact h.annulus t (fun hs => by linarith [hs.2])
  · intro t
    exact (by simpa only [iteratedDeriv_one] using h.jets 1 t :
      ‖deriv f t‖ ≤ J 1).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

def generalStreetPaperAtomDot (i : MaskIndex) (hψ : PaperDyadicBumpDot J (ψ i))
    (hχ : PaperDyadicBumpDot J (χ i)) :
    GeneralStreetL2Dot ν →L[ℂ] GeneralStreetL2Dot ν :=
  generalStreetAtomDot ν g hg r ψ χ i hψ.localBump hχ.localBump

theorem generalStreetPaperAtom_norm_bound_dot (i : MaskIndex)
    (hψ : PaperDyadicBumpDot J (ψ i)) (hχ : PaperDyadicBumpDot J (χ i)) :
    ‖generalStreetPaperAtomDot ν g hg r J ψ χ i hψ hχ‖ ≤
      (6*paperDyadicBudgetDot J)^2 := by
  let A := paperDyadicBudgetDot J
  have hA : 0 ≤ A := paperDyadicBudget_nonneg_dot J
  apply (integratedKernel_norm_bound_dot
    (generalStreetAtomKernelDot ν g hg r ψ χ i hψ.localBump hχ.localBump)).trans
  change (∫ z : ℝ×ℝ, ‖maskWeight ψ χ 0 0 r i z‖ ∂(volume.prod volume)) ≤ _
  have he : (fun z : ℝ×ℝ => ‖maskWeight ψ χ 0 0 r i z‖) =
      fun z => ‖ψ i z.1‖*‖χ i z.2‖ := by
    funext z
    simp [maskWeight,shiftCharacterDot,mul_comm]
  rw [he,integral_prod_mul (fun t => ‖ψ i t‖) (fun t => ‖χ i t‖),pow_two]
  have h1 := (generalStreetPaperProfile_three_dot J hψ).mass_bound (by norm_num) hA
  have h2 := (generalStreetPaperProfile_three_dot J hχ).mass_bound (by norm_num) hA
  exact mul_le_mul (by simpa only [show 2*(3:ℝ)=6 by norm_num] using h1)
    (by simpa only [show 2*(3:ℝ)=6 by norm_num] using h2)
    (integral_nonneg (fun _ => norm_nonneg _)) (by positivity)

end AtomMass

section Receiver
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [SigmaFinite μ] [IsHaarMeasure μ]
  (g : ℝ×ℝ → G) (hg : Continuous g)

/-- The actual dyadic gap-index map, into absolute bidegrees.
The original mask is arbitrary; it is not assumed rectangular. -/
def generalStreetAbsoluteIndexDot (p : MaskIndex) : ℕ×ℕ := (p.1,p.1+p.2)

theorem generalStreetAbsoluteIndex_injective_dot :
    Function.Injective generalStreetAbsoluteIndexDot := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  have h1 : i=j := congrArg Prod.fst h
  have h2 : i+k=j+l := congrArg Prod.snd h
  exact Prod.ext h1 (by omega)

/-- The precise remaining almost-orthogonality input on the actual
right-Haar and central-coordinate representation. The radius is
fixed before profile seminorms. The selected word power and exponent
and its bound may depend on the common budget, but never on a mask,
scale or pair. For each far pair one coordinate is finer by maximal
absolute-index distance, with *no* restriction in the other coordinate. -/
def GeneralStreetOrderedFineWordInputDot : Prop := by
  let : IsFiniteMeasureOnCompacts μ.inv := generalStreet_inv_finiteOnCompacts_dot μ
  exact ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ J : ℕ→ℝ,
    ∃ m L : ℕ, 0 < L ∧ ∃ C «λ₀» : ℝ, 1 ≤ C ∧ 0 < «λ₀» ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ→ℂ)
        (hψ : ∀ p∈s, PaperDyadicBumpDot J (ψ p))
        (hχ : ∀ p∈s, PaperDyadicBumpDot J (χ p)),
      let T := fun i : ↥s => generalStreetPaperAtomDot μ.inv g hg r J ψ χ
        i (hψ i i.2) (hχ i i.2)
      ∀ i j : ↥s, ∀ axis flip : Bool,
        generalAOFineAxisDot axis (generalStreetAbsoluteIndexDot i) (generalStreetAbsoluteIndexDot j) →
        ∀ «λ» : ℝ, 0 < «λ» → «λ» ≤ «λ₀» →
        (1/2:ℝ)^(Nat.dist (generalAOAxisCoordDot axis (generalStreetAbsoluteIndexDot i))
          (generalAOAxisCoordDot axis (generalStreetAbsoluteIndexDot j))) ≤ «λ»^L →
        ‖(generalAOSignedPairDot flip (T i) (T j) *
          star (generalAOSignedPairDot flip (T i) (T j)))^(2^m)‖ ≤ C*«λ»

/-- Unit-amplitude scalar estimate on actual compact left-Haar
windows, conditional only on the explicit small-ratio positive-word
input. The central character transfer uses the checked author
StreetMask.modulate, not a new modulation theorem. -/
theorem generalStreetOrderedScalar_from_fine_word_dot
    (hSmall : GeneralStreetOrderedFineWordInputDot μ g hg) :
    ∃ S T : Set G, PaperHaarWindowsDot μ S T ∧ GeneralOrderedProductScalarInputDot μ S T g := by
  let : IsFiniteMeasureOnCompacts μ.inv := generalStreet_inv_finiteOnCompacts_dot μ
  obtain ⟨r₀,hr₀,hWord⟩ := hSmall
  obtain ⟨S,hS,hSn⟩ := exists_compact_mem_nhds (1:G)
  let T := (fun p : G×(ℝ×ℝ) => p.1*g p.2) ''
    (S ×ˢ closedBall (0:ℝ×ℝ) (2*r₀))
  have hT : IsCompact T := (hS.prod (isCompact_closedBall _ _)).image
    (continuous_fst.mul (hg.comp continuous_snd))
  have htr : ∀ h∈S, ∀ z : ℝ×ℝ, |z.1|≤2*r₀ → |z.2|≤2*r₀ → h*g z ∈ T := by
    intro h hh z hz1 hz2
    refine ⟨(h,z),⟨hh,?_⟩,rfl⟩
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le hz1 hz2
  have hSp : μ S ≠ 0 :=
    (measure_pos_of_nonempty_interior μ ⟨1,mem_interior_iff_mem_nhds.mpr hSn⟩).ne'
  refine ⟨S,T,⟨hS.isClosed.measurableSet,hT.isClosed.measurableSet,hSp,
    hS.measure_lt_top.ne,hT.measure_lt_top.ne⟩,r₀,hr₀,htr,?_⟩
  obtain ⟨c,_,hc,_,hOut,_⟩ := generalStreet_haar_inv_local_compare_dot μ S hS
  obtain ⟨_,d,_,hd,_,hIn⟩ := generalStreet_haar_inv_local_compare_dot μ T hT
  intro J
  obtain ⟨m,L,hL,C,«λ₀»,hC,«hλ₀»,h⟩ := hWord J
  let M := (6*paperDyadicBudgetDot J)^2
  let N := max C ((M^2)^(generalAOPositivePowerDot m)/«λ₀») *
    (4*(generalAOCotlarBinDot (generalAOPositivePowerDot m) L : ℝ))^2
  have hN : 0 ≤ N := by
    unfold N
    exact mul_nonneg (le_trans (zero_le_one.trans hC) (le_max_left _ _)) (sq_nonneg _)
  let R := 2*r₀
  let B := Real.sqrt ((c*d).toReal*N^2)
  let K := streetCost R B
  have hK : 0 ≤ K := by unfold K streetCost coordinateCost; exact Real.sqrt_nonneg _
  refine ⟨K,hK,?_⟩
  intro r hr hrr s ψ χ hψ hχ a b
  let U := fun i : ↥s => generalStreetPaperAtomDot μ.inv g hg r J ψ χ
    i (hψ i i.2) (hχ i i.2)
  have hi : Function.Injective (fun p : ↥s => generalStreetAbsoluteIndexDot p) :=
    generalStreetAbsoluteIndex_injective_dot.comp Subtype.val_injective
  have hOp : ‖∑ i, U i‖ ≤ N := by
    rcases subsingleton_or_nontrivial (GeneralStreetL2Dot μ.inv) with hsub | hnon
    · let := hsub
      rw [show (∑ i, U i)=0 from Subsingleton.elim _ _ ,norm_zero]
      exact hN
    · let := hnon
      exact generalAOMask_from_small_ratio_word_dot _ hi U m L hL C M «λ₀» hC
        (sq_nonneg _) (fun i => generalStreetPaperAtom_norm_bound_dot μ.inv g hg r J ψ χ
          i (hψ i i.2) (hχ i i.2)) «hλ₀» (h r hr hrr s ψ χ hψ hχ)
  have hRight : StreetMask μ.inv S T g s ψ χ r R N :=
    generalStreetMask_of_atom_sum_dot μ.inv g hg r ψ χ s
      (fun p hp => (hψ p hp).localBump) (fun p hp => (hχ p hp).localBump)
      S T hT R N hN hOp
  have hLeft : StreetMask μ S T g s ψ χ r R B :=
    generalStreetEstimate_compare_measures_dot hc hd hOut hIn hRight
  exact hLeft.modulate hr (by dsimp [R]; linarith)
    (fun p hp => (hψ p hp).localBump) (fun p hp => (hχ p hp).localBump) a b

end Receiver

section BothOrders
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) (μ : Measure G) [SigmaFinite μ] [IsHaarMeasure μ]

/-- The compact-window scalar interface in both orders, using the
same genuine symmetric product and its coordinate reversal. No
assumption about independent amplitude transfer is introduced. -/
theorem generalStreetBothOrders_from_fine_word_dot (X Y : ℝ→G)
    (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y)
    (hword : GeneralStreetOrderedFineWordInputDot μ
      (fun p : ℝ×ℝ => Y p.2 * X p.1 * Y p.2)
      (((hY.continuous.comp continuous_snd).mul (hX.continuous.comp continuous_fst)).mul
        (hY.continuous.comp continuous_snd)))
    (hwordSwap : GeneralStreetOrderedFineWordInputDot μ
      ((fun p : ℝ×ℝ => Y p.2 * X p.1 * Y p.2) ∘ Prod.swap)
      ((((hY.continuous.comp continuous_snd).mul (hX.continuous.comp continuous_fst)).mul
        (hY.continuous.comp continuous_snd)).comp continuous_swap)) :
    let g := fun p : ℝ×ℝ => Y p.2 * X p.1 * Y p.2
    ∃ S T S' T' : Set G, PaperHaarWindowsDot μ S T ∧ PaperHaarWindowsDot μ S' T' ∧
      GeneralOrderedProductScalarInputDot μ S T g ∧
      GeneralOrderedProductScalarInputDot μ S' T' (g ∘ Prod.swap) := by
  obtain ⟨S,T,hS,h₁⟩ := generalStreetOrderedScalar_from_fine_word_dot _ _ _ hword
  obtain ⟨S',T',hS',h₂⟩ := generalStreetOrderedScalar_from_fine_word_dot _ _ _ hwordSwap
  exact ⟨S,T,S',T',hS,hS',h₁,h₂⟩

end BothOrders

#print axioms generalStreetPaperProfile_three_dot
#print axioms generalStreetPaperAtom_norm_bound_dot
#print axioms generalStreetAbsoluteIndex_injective_dot
#print axioms generalStreetOrderedScalar_from_fine_word_dot
#print axioms generalStreetBothOrders_from_fine_word_dot

end Wigner.SupplementPV
